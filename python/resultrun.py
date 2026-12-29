#!/usr/bin/env python3
"""共享的结果落盘 runner：stdout 同步写入 results/<name>.md（e1 模式）。

用法：
    if __name__ == "__main__":
        from resultrun import run_with_md
        run_with_md(main, "e4_dropout.md")
"""
import pathlib
import sys


def run_with_md(main, md_name):
    out_dir = pathlib.Path(__file__).resolve().parent.parent / "results"
    out_dir.mkdir(exist_ok=True)

    class _Tee:
        def __init__(self, *streams):
            self.streams = streams

        def write(self, s):
            for st in self.streams:
                st.write(s)
            return len(s)

        def flush(self):
            for st in self.streams:
                st.flush()

    f = open(out_dir / md_name, "w", encoding="utf-8", newline="\n")
    saved = sys.stdout
    sys.stdout = _Tee(saved, f)
    try:
        main()
        sys.stdout.flush()
    finally:
        sys.stdout = saved
        f.close()
