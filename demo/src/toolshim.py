"""Apply the benchmark sandbox when the proof launcher reruns extraction."""
import os
from pathlib import Path
import sys

from .engine import sandbox


if __name__ == "__main__":
  workspace = Path(sys.argv[1])
  tool = Path(sys.argv[2])
  argv = sandbox(workspace, [tool, *sys.argv[4:]], extra=[tool.parent], charon=sys.argv[3] == "CHARON")
  os.execvp("prlimit", ["prlimit", "--as=17179869184", "--", *argv])
