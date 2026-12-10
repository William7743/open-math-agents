"""Split the generated certificate into separately kernel-checked modules."""

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
source = (ROOT / "Certificate20.lean").read_text(encoding="utf-8")
start = source.index("private theorem block0 :")
end = source.index("private theorem joined0_0 :")
main_start = source.index("/-- Every even index")
base = source[:start].replace(
    "import Mathlib",
    "import Mathlib.Data.Nat.Totient\n"
    "import Mathlib.Data.Nat.Factorial.Basic\n"
    "import Mathlib.Tactic.NormNum",
    1,
).replace(
    "set_option maxHeartbeats 0",
    "set_option Elab.async false\nset_option maxHeartbeats 0",
    1,
)
for old, new in [
    ("private def Band", "def Band"),
    ("private theorem joinBands", "theorem joinBands"),
    ("private theorem checkedBand", "theorem checkedBand"),
]:
    base = base.replace(old, new, 1)
(ROOT / "Certificate20Base.lean").write_text(base + "end Certificate20\n", encoding="utf-8")

blocks = re.findall(
    r"private theorem (block\d+) : Band (\d+) (\d+) :=\n[ ]*checkedBand \d+ \d+ \(by decide \+kernel\)",
    source[start:end],
)
if not blocks or blocks[0][1] != "0" or blocks[-1][2] != "25000":
    raise ValueError("Expected all 25,000 rows in Certificate20.lean")
for (_, _, hi), (_, lo, _) in zip(blocks, blocks[1:]):
    if hi != lo:
        raise ValueError(f"Gap in the certificate at rows {hi}, {lo}")
modules = []
bands = []
for i in range(0, len(blocks), 16):
    group = blocks[i:i+16]
    module = f"Certificate20Part{i//16:02}"
    band = f"part{i//16:02}"
    lo, hi = group[0][1], group[-1][2]
    buffer = [
        "import Certificate20Base", "", "namespace Certificate20", "",
        "set_option Elab.async false", "set_option maxHeartbeats 0",
        "set_option maxRecDepth 20000", "",
    ]
    for name, a, b in group:
        buffer.extend([
            f"private theorem {name} : Band {a} {b} :=",
            f"  checkedBand {a} {int(b)-int(a)} (by decide +kernel)", "",
        ])
    expr = group[-1][0]
    for name, _, _ in reversed(group[:-1]):
        expr = f"joinBands {name} ({expr})"
    buffer.extend([f"theorem {band} : Band {lo} {hi} :=", "  " + expr, "", "end Certificate20", ""])
    (ROOT / f"{module}.lean").write_text("\n".join(buffer), encoding="utf-8")
    modules.append(module)
    bands.append(band)

expr = bands[-1]
for band in reversed(bands[:-1]):
    expr = f"joinBands {band} ({expr})"
assembly = "\n".join(f"import {m}" for m in modules) + "\n\nnamespace Certificate20\n\n"
assembly += f"private theorem combined : Band 0 25000 :=\n  {expr}\n\n"
assembly += source[main_start:].replace("joined7_0", "combined", 1)
(ROOT / "Certificate20Modular.lean").write_text(assembly, encoding="utf-8")

audit = "\n".join([
    "import Certificate20Modular", "",
    "#print axioms Certificate20.even_split_five",
    "#print axioms Certificate20.even_split", "",
])
(ROOT / "Certificate20Audit.lean").write_text(audit, encoding="utf-8")
print("Certificate20Base", *modules, "Certificate20Modular", "Certificate20Audit")
