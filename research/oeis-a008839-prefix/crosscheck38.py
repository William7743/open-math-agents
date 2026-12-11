"""Check the reported first-zero positions using binary residues and decimal strings."""
import json
from pathlib import Path
from verify_samples38 import RESIDUES


def first_zero_binary(k):
    width = min(128, k // 2)
    c = pow(5, k - width, 1 << width)
    # The entire suffix is a product of at most 'width' decimal digits.
    word = str(5**width * c).zfill(width)
    assert len(word) == width
    i = word[::-1].find("0")
    assert i >= 0, (k, width)
    return i


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    data = json.loads(Path(__file__).with_name("samples38.json").read_bytes())
    assert len(set(RESIDUES)) == data["h1_residue_count"] == 77
    for name, end in [("H1", 200000), ("unfiltered", 10000)]:
        sample = data[name]
        assert sample["inclusive_range"] == [59, end]
        result = {k: first_zero_binary(k) for k in range(59, end + 1)
                  if name == "unfiltered" or k % 1024 in RESIDUES}
        maximum = max(result.values())
        assert len(result) == sample["checked"]
        assert maximum == sample["max_first_zero"]
        assert [k for k, i in result.items() if i == maximum] == sample["maximizers"]
        assert sample["no_zero"] == [] and sample["smallest_exception"] is None
        print(name, len(result), maximum, sample["maximizers"])


if __name__ == "__main__":
    main()

