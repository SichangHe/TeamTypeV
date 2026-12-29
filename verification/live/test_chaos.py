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
        self.assertTrue(await c.problems(last_try=True))

    async def test_unrelated_copy_does_not_excuse_a_restored_line(self) -> None:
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

        async def copy_of(name: str) -> None:
            await c.lua("a", f'''
            local copy = vim.api.nvim_create_buf(true, false)
            local other = vim.fn.bufnr("{name}")
            vim.api.nvim_buf_set_lines(copy, 0, -1, false, vim.api.nvim_buf_get_lines(other, 0, -1, true))
            if "{name}" == "open0.txt" then vim.api.nvim_buf_set_lines(copy, -2, -1, false, {{}}) end
            vim.bo[copy].modified = true
            vim.notify("TeamTypeV lost the reply for " .. vim.uri_from_bufnr(other) ..
                ". Compare your copy with :buffer " .. copy)'''.replace("\n", " "))

        await copy_of("open1.txt")
        self.assertIn(f"open0.txt: deleted {marker} is back", await c.problems(last_try=True))
        await copy_of("open0.txt")
        self.assertEqual([], await c.problems(last_try=True))
        self.assertIn(marker, c.in_copies)
