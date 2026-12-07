"""Transcribe the finite 8-port binary rotation systems used in Appendix CD."""
import argparse
import json
import sys
from pathlib import Path

project = Path(__file__).resolve().parents[1]
archive = project.parent
sys.path.insert(0, str(archive))
from binary_double_transfer import single_parts


def array(xs):
    return "#[" + ",".join(str(x) for x in xs) + "]"


def generate():
    states = json.loads((archive / "binary-double-tables.json").read_text())["states"]
    parts = single_parts(7)
    lines = ["import Std", "", "/-! Cyclically ordered half-edges for Appendix CD.",
             "Boundary ports come first; each successive triple is a trivalent vertex.",
             "The reflected sheet has reversed cyclic orders. -/", "namespace MuThree.Double.Fragments", "",
             "def states : Array (Array Nat) := #[", ",\n".join("  " + array(s) for s in states) + "]"]
    for (ports, graph), name in zip(parts, ["capL", "pieceA", "pieceD", "capR"], strict=True):
        assert len(graph) % 3 == ports % 3
        lines += ["", f"def {name} : Array Nat :=", "  " + array(graph)]
    return "\n".join(lines + ["", "end MuThree.Double.Fragments", ""])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    target = project / "WebReduction/Fragments.lean"
    value = generate()
    if args.check:
        if target.read_text() != value:
            sys.exit("The archived cap, fragment or state darts have changed.")
    else:
        target.write_text(value)
