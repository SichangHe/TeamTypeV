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
        await c.edit_from_outside("a", CLOSED_FILES[0])
        marker, target = next(iter(c.present.items()))
        c.present.clear()
        c.uncertain.add(marker)
        other = next(name for name in CLOSED_FILES if name != target)
        for person in c.people:
            (c.work / person / other).write_text(c.text("a", target))
        (c.work / "a" / target).write_text(c.text("b", target))
        self.assertTrue(await c.problems())

    async def test_restored_line(self) -> None:
        c = self.run_state
        marker = c.new_marker("a", "nvim", "open0.txt")
        c.present[marker] = "open0.txt"
        for person in c.people:
            path = c.work / person / "open0.txt"
            path.write_text(path.read_text() + marker + "\n")
            await c.lua(person, 'vim.cmd("edit! open0.txt")')
        await c.edit_in_nvim("a")
        self.assertIn(marker, c.deleted)
        await c.lua("a", 'vim.cmd("edit! open0.txt")')
        self.assertIn(f"open0.txt: deleted {marker} is back", await c.problems())

    async def test_lost_line(self) -> None:
        """Also once the editor that typed it quit."""
        c = self.run_state
        marker = c.new_marker("a", "nvim", "open0.txt")
        c.present[marker] = "open0.txt"
        c.confirm_round()
        await c.settle_editor_gone("a")
        await c.start_editor("a")
        self.assertIn(f"open0.txt: lost {marker}", await c.problems())
