"""The usage guide's Python blocks, run in order in one session (MODEL_GUIDE.md)."""
import contextlib
import io
import re
from pathlib import Path

from python_model import check

GUIDE = Path(__file__).resolve().parent.parent / "MODEL_GUIDE.md"


def blocks(language):
    return re.findall(rf"```{language}\n(.*?)```", GUIDE.read_text(), flags=re.S)


def section_guide():
    session = {}
    for i, code in enumerate(blocks("python")):
        out = io.StringIO()
        try:
            with contextlib.redirect_stdout(out):
                exec(compile(code, f"MODEL_GUIDE.md python block {i + 1}", "exec"), session)
            ok, detail = True, ""
        except Exception as e:  # report the block that failed
            ok, detail = False, f"{type(e).__name__}: {e}"
        check(f"MODEL_GUIDE.md python block {i + 1} runs", ok, detail)
    check("the guide has its python blocks", len(blocks("python")) >= 5)
