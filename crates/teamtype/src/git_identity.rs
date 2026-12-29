// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Who a forwarded Git command commits as. Git runs on the sharer, so without this every guest's
//! commits carry the sharer's name. A guest's client sends the name and email from its own Git
//! configuration with each request, and the sharer uses them only when it opted in
//! (`share --allow-git-identity` or `--allow-any-git-identity`) and they pass the checks here.
//! The decision is a pure function so that its properties are tested and proved
//! (`verification/daemon_proof/git_identity.rs`).

use serde::{Deserialize, Serialize};

const MAX_FIELD_BYTES: usize = 200;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Identity {
    pub name: String,
    pub email: String,
}

impl Identity {
    /// Whether Git can use the identity as author without it breaking the commit's header or
    /// naming someone it does not mean to: no control characters (a newline would add a header
    /// line), no angle brackets (they delimit the email), a name, and an email with an `@` and no
    /// spaces.
    #[must_use]
    pub fn is_valid(&self) -> bool {
        let clean = |text: &str| {
            text.len() <= MAX_FIELD_BYTES
                && !text.chars().any(|c| c.is_control() || c == '<' || c == '>')
        };
        !self.name.trim().is_empty()
            && clean(&self.name)
            && clean(&self.email)
            && !self.email.contains(char::is_whitespace)
            && self
                .email
                .split_once('@')
                .is_some_and(|(user, host)| !user.is_empty() && !host.is_empty())
    }

    /// `Name <email>`, as written on the command line and shown in logs.
    #[must_use]
    pub fn display(&self) -> String {
        format!("{} <{}>", self.name, self.email)
    }

    /// The inverse of [`Identity::display`].
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        let (name, rest) = text.rsplit_once('<')?;
        let email = rest.strip_suffix('>')?;
        let identity = Self {
            name: name.trim().to_owned(),
            email: email.trim().to_owned(),
        };
        identity.is_valid().then_some(identity)
    }
}

/// What the sharer lets guests commit as.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum Policy {
    /// Guests' commits carry the sharer's identity (the default).
    #[default]
    Off,
    /// Any valid identity a guest sends.
    Any,
    /// Only these.
    Allowed(Vec<Identity>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Decision {
    /// Run Git with this author and committer.
    Use(Identity),
    /// Run Git as the sharer; the guest sent nothing usable.
    Sharer,
    /// Run Git as the sharer, and tell the guest why its identity was not used.
    Refused(String),
}

/// The identity to run a guest's Git command as. Never anything the guest did not send, and
/// never one that is invalid or, with a list, not on it.
#[must_use]
pub fn decide(policy: &Policy, requested: Option<&Identity>) -> Decision {
    let Some(identity) = requested else {
        return Decision::Sharer;
    };
    if !identity.is_valid() {
        return Decision::Refused(
            "the name or email in your Git configuration is not usable".into(),
        );
    }
    match policy {
        Policy::Off => Decision::Refused(
            "the sharer has not allowed guests to commit under their own Git identity".into(),
        ),
        Policy::Any => Decision::Use(identity.clone()),
        Policy::Allowed(list) if list.contains(identity) => Decision::Use(identity.clone()),
        Policy::Allowed(_) => Decision::Refused(format!(
            "the sharer does not allow {} (ask them to run `share --allow-git-identity '{}'`)",
            identity.display(),
            identity.display()
        )),
    }
}

/// Whether the Git command may make a commit (so an unused identity is worth a message).
#[must_use]
pub fn may_commit(args: &[Vec<u8>]) -> bool {
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        if arg.as_slice() == b"-c" {
            args.next();
        } else if !arg.starts_with(b"-") {
            return [
                b"commit".as_slice(),
                b"merge",
                b"rebase",
                b"cherry-pick",
                b"revert",
                b"tag",
                b"am",
                b"pull",
                b"stash",
            ]
            .contains(&arg.as_slice());
        }
    }
    false
}

/// The identity from the local Git configuration: both name and email, else none. `git` is the
/// path of the real Git: in an activated shell, `git` on the PATH is `teamtypev git`.
#[must_use]
pub fn from_local_git_config(git: &std::path::Path, cwd: &std::path::Path) -> Option<Identity> {
    let get = |key: &str| {
        let output = std::process::Command::new(git)
            .args(["config", "--get", key])
            .current_dir(cwd)
            .stdin(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .output()
            .ok()?;
        let value = String::from_utf8(output.stdout).ok()?.trim().to_owned();
        (output.status.success() && !value.is_empty()).then_some(value)
    };
    Some(Identity {
        name: get("user.name")?,
        email: get("user.email")?,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn id(name: &str, email: &str) -> Identity {
        Identity {
            name: name.into(),
            email: email.into(),
        }
    }

    #[test]
    fn unusable_identities_are_invalid() {
        assert!(id("Ann Lee", "ann@example.org").is_valid());
        for bad in [
            id("", "a@b"),
            id("  ", "a@b"),
            id("Ann\nauthor: Bo", "a@b"),
            id("Ann <x>", "a@b"),
            id("Ann", "a b@c"),
            id("Ann", "no-at"),
            id("Ann", "@host"),
            id("Ann", "user@"),
            id("Ann", "a@b>"),
            id(&"n".repeat(300), "a@b"),
        ] {
            assert!(!bad.is_valid(), "{bad:?}");
        }
    }

    #[test]
    fn display_and_parse_agree() {
        let ann = id("Ann Lee", "ann@example.org");
        assert_eq!(Identity::parse(&ann.display()), Some(ann));
        assert_eq!(Identity::parse("no brackets"), None);
        assert_eq!(Identity::parse("A <bad>"), None);
    }

    #[test]
    fn decisions_follow_the_policy() {
        let (ann, bo) = (id("Ann", "ann@x.org"), id("Bo", "bo@x.org"));
        assert_eq!(decide(&Policy::Any, None), Decision::Sharer);
        assert!(matches!(
            decide(&Policy::Off, Some(&ann)),
            Decision::Refused(_)
        ));
        assert_eq!(decide(&Policy::Any, Some(&ann)), Decision::Use(ann.clone()));
        let only_ann = Policy::Allowed(vec![ann.clone()]);
        assert_eq!(decide(&only_ann, Some(&ann)), Decision::Use(ann.clone()));
        assert!(matches!(decide(&only_ann, Some(&bo)), Decision::Refused(_)));
        assert!(matches!(
            decide(&Policy::Any, Some(&id("Ann\n", "a@b"))),
            Decision::Refused(_)
        ));
    }

    #[test]
    fn commit_commands_are_recognized_after_global_options() {
        let args = |parts: &[&str]| {
            parts
                .iter()
                .map(|p| p.as_bytes().to_vec())
                .collect::<Vec<_>>()
        };
        assert!(may_commit(&args(&["commit", "-m", "x"])));
        assert!(may_commit(&args(&[
            "--no-pager",
            "-c",
            "gc.auto=0",
            "merge",
            "b"
        ])));
        assert!(!may_commit(&args(&["status"])));
        assert!(!may_commit(&args(&["--version"])));
    }
}
