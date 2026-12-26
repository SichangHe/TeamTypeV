"""Check the chaos judge against deliberately corrupted files."""

from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import IsolatedAsyncioTestCase

from chaos import CLOSED_FILES, OPEN_FILES, Chaos


class JudgeTest(IsolatedAsyncioTestCase):
    async def asyncSetUp(self) -> None:
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.run_state = c = Chaos(Path(temp.name), 2, 3, 60)
        self.addAsyncCleanup(c.close)
        for person in c.people:
            (c.work / person).mkdir()
            for name in OPEN_FILES + CLOSED_FILES:
                (c.work / person / name).write_text("top\nanchor-a\nanchor-b\nanchor-c\n")
            await c.start_editor(person)

    async def test_wrong_file(self) -> None:
        c = self.run_state
        await c.edit_from_outside("a")
        marker, target = next(iter(c.present.items()))
        c.present.clear()
        c.uncertain.add(marker)
        other = next(name for name in CLOSED_FILES if name != target)
        for person in c.people:
            (c.work / person / other).write_text(c.text("a", target))
        (c.work / "a" / target).write_text(c.text("b", target))
        self.assertTrue(await c.problems(last_try=True))
