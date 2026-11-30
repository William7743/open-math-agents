import RowTail
import RowCount

/-! Certify a contiguous range of the odd-jump counting problem.
Each prefix is evaluated only until it reaches an offset flanked by primes.
The unit tail and the bound on intermediate differences exclude unsampled
canonical points as well as certifying the count at the sampled point. -/

open OeisA166944

namespace RowChain

def count (r e : ℕ) : ℕ :=
  (((Finset.Ioc (r+2) e).filter (fun n => 1 < d n)).filter (fun n => n%2 ≠ 0)).card

def budget (r : ℕ) : ℕ :=
  let blocks := (r-2)/(2*(4*r+1).sqrt)
  blocks - 2*blocks/3

def Through (q : ℕ) : Prop :=
  a (q+2) = 3*q ∧ ∀ r : ℕ, 661≤r → r<q → d (r+2)=r → count r (2*r) ≤ budget r

theorem advance {r q k z : ℕ} (past : Through r) (hr : 661≤r)
    (hk : r+2+k ≤ 2*r) (hq : 2*r ≤ q+1) (ho : q%2=1)
    (pr : (q-2).Prime ∧ q.Prime) (hcalc : rowState r k = (q-1,z))
    (hz : z ≤ budget r) : Through q := by
  let b := r+2+k
  have hb : b ≤ 2*r := hk
  have spec := rowState_spec r k hr past.1
  rw [hcalc] at spec
  have off : q-1 = a b - b := spec.1
  have start : a b = b+(q-1) := by omega
  have hp : ((q-1)-1).Prime ∧ ((q-1)+1).Prime := by
    simpa only [show q-1-1=q-2 by omega, show q-1+1=q by omega] using pr
  have lock := RowTail.locked (by dsimp [b]; omega : 2≤b) (by omega : 6≤q-1)
    (by omega : (q-1)%2=0) start (by omega : b≤(q-1)+2) hp
  have last : a (q+2) = 3*q := by
    simpa only [show q-1+3=q+2 by omega, show q-1+1=q by omega] using lock.2.1
  refine ⟨last, ?_⟩
  intro t ht htq hit
  rcases lt_trichotomy t r with h|h|h
  · exact past.2 t ht h hit
  · subst t
    have same : ((Finset.Ioc (r+2) (2*r)).filter (fun n => 1 < d n)).filter (fun n => n%2≠0) =
        ((Finset.Ioc (r+2) b).filter (fun n => 1 < d n)).filter (fun n => n%2≠0) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hl,hu⟩,hd⟩,ho'⟩
        refine ⟨⟨⟨hl,?_⟩,hd⟩,ho'⟩
        by_contra! hn
        have := (lock.2.2 n hn (by omega)).1
        omega
      · rintro ⟨⟨⟨hl,hu⟩,hd⟩,ho'⟩
        exact ⟨⟨⟨hl,hu.trans hb⟩,hd⟩,ho'⟩
    unfold count
    rw [same]
    exact (show z = _ from spec.2) ▸ hz
  · exfalso
    by_cases hh : t+2 ≤ 2*r
    · have := RowTail.early_bound (by omega : 7≤r) past.1 (by omega : r+2<t+2) hh
      omega
    · have := (lock.2.2 (t+2) (by omega) (by omega)).1
      omega

end RowChain
