"""Generate certificate modules from the event log, including proofs for skipped intervals."""
import json
import subprocess
import sys
from pathlib import Path

rows = json.loads(Path("RowScan.json").read_text(encoding="utf-8-sig"))
count = int(sys.argv[1]) if len(sys.argv) > 1 else len(rows)
if not 1 <= count <= len(rows):
    raise ValueError("interval count outside event log")
needed = set()
text = """import RowChain
import RowChunk
import RowPacked
import RowPrimes

/-! A contiguous finite bound for the odd-index jump count in OEIS A166944. -/

open OeisA166944 RowChain
namespace RowCertified

set_option maxRecDepth 16000 in
private theorem seed : Through 661 := by
  refine ⟨by decide +kernel, ?_⟩
  intro r hr he
  omega
"""
prior = "seed"
for i, row in enumerate(rows[:count]):
    r, q, k, z = (row[j] for j in ("r", "next_r", "k", "odd_jumps"))
    needed.update([q - 2, q])
    stage = f"stage{i+1}"
    lines = [
        "set_option maxRecDepth 24000 in", "set_option maxHeartbeats 0 in",
        f"private theorem {stage} : Through {q} := by",
        f"  have h0 : rowState {r} 0 = ({2*r-2},0) := rfl"]
    number = 0
    base = endpoint = r + 2
    c, odd = 2*r - 2, 0

    def checkpoint(end, skip=None):
        global number, base
        if base == end:
            return
        off = base-r-2
        length = end-base
        old = f"h{number}"
        number += 1
        lines.append(f"  have h{number} : rowState {r} {end-r-2} = ({c},{odd}) := by")
        if skip is None:
            lines.append(f"    exact row_chunk_cert {old} {length} (by decide +kernel)")
        else:
            lists = [[int(p) for p, e in fs.items() for _ in range(e)] for fs in skip]
            certs = []
            for primes in lists:
                needed.update(primes)
                lemmas = ", ".join(f"RowPrimes.p{p}" for p in sorted(set(primes)))
                certs.append(f"(by simp [{lemmas}])")
            lines.extend([
                f"    exact rowState_skip {r} {off} {length} {c} {odd} {lists[0]} {lists[1]}",
                f"      (by decide) (by decide) (by decide) (by decide) {certs[0]} {certs[1]}",
                f"      {old} (by decide +kernel)"])
        base = end

    for event in row["events"]:
        n = event["n"]
        if n - endpoint - 1 > 1000:
            checkpoint(endpoint)
            checkpoint(n-1, event["factors_before"])
        elif n - base > 1500:
            checkpoint(endpoint)
        endpoint, c, odd = n, event["c"], odd + n % 2
    checkpoint(endpoint)
    assert (base-r-2,c,odd) == (k,q-1,z)
    lines.extend([
        f"  exact advance (r := {r}) (k := {k}) (z := {z}) {prior} (by decide) (by decide)",
        f"    (by decide) (by decide) ⟨RowPrimes.p{q-2}, RowPrimes.p{q}⟩ h{number} (by decide +kernel)"])
    text += "\n" + "\n".join(lines) + "\n"
    prior = stage
text += f"""
theorem bounded (r : ℕ) (hr : 661 ≤ r) (hu : r < {q}) (h : d (r+2) = r) :
    count r (2*r) ≤ budget r := {prior}.2 r hr hu h
#print axioms bounded
end RowCertified
"""
Path("RowCertified.lean").write_bytes(text.encode("utf-8"))
subprocess.run([sys.executable, "RowPrimes.py", *map(str, sorted(needed))], check=True)
print(f"{count} intervals, exclusive upper limit {q}, {len(needed)} distinct requested primes")

