import RowCount

/-! Evaluate a short piece of the recursion from a verified checkpoint. -/
namespace OeisA166944

def rowChunk (base : ℕ) (start : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => start
  | j+1 =>
    let state := rowChunk base start j
    let n := base+j+1
    let g := (if n%2=0 then n else n-2).gcd (base+j+state.1)
    (state.1+(g-1), state.2 + if 1<g ∧ n%2≠0 then 1 else 0)

theorem row_chunk {r k : ℕ} {a z : ℕ} (start : rowState r k = (a,z))
    (len : ℕ) : rowState r (k+len) = rowChunk (r+2+k) (a,z) len := by
  induction len with
  | zero => exact start
  | succ j ih =>
    rw [← Nat.add_assoc, rowState, rowChunk, ih]
    rw [← Nat.add_assoc (r+2) k j]
    rfl

theorem row_chunk_cert {r k a z a' z' : ℕ} (start : rowState r k = (a,z))
    (len : ℕ) (h : rowChunk (r+2+k) (a,z) len = (a',z')) :
    rowState r (k+len) = (a',z') := (row_chunk start len).trans h

end OeisA166944
