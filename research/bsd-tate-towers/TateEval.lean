import Mathlib

namespace TateEval

/-- Compatible towers for multiplication by two, starting at zero. -/
def towers (A : Type*) [AddCommGroup A] : AddSubgroup (ℕ → A) where
  carrier := {t | t 0 = 0 ∧ ∀ k, (2 : ℕ) • t (k + 1) = t k}
  zero_mem' := by
    simp
  add_mem' := by
    rintro a b ⟨ha₀, ha⟩ ⟨hb₀, hb⟩
    exact ⟨by simp [ha₀, hb₀], fun k => by simp [ha k, hb k]⟩
  neg_mem' := by
    rintro a ⟨ha₀, ha⟩
    exact ⟨by simp [ha₀], fun k => by simp [ha k]⟩

/-- Evaluation at a coordinate of a compatible tower. -/
def eval (A : Type*) [AddCommGroup A] (n : ℕ) : towers A →+ A where
  toFun t := (t : ℕ → A) n
  map_zero' := rfl
  map_add' _ _ := rfl

theorem eval_smul_shift {A : Type*} [AddCommGroup A] (t : towers A) (k j : ℕ) :
    (2 ^ j : ℕ) • (t : ℕ → A) (k + j) = (t : ℕ → A) k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_smul]
    change (2 ^ j : ℕ) • ((2 : ℕ) • (t : ℕ → A) ((k + j) + 1)) = (t : ℕ → A) k
    rw [t.property.2 (k + j), ih]

theorem ker_eval (A : Type*) [AddCommGroup A] (n : ℕ) :
    (eval A n).ker = (nsmulAddMonoidHom (α := towers A) (2 ^ n)).range := by
  ext t
  constructor
  · intro ht
    change (t : ℕ → A) n = 0 at ht
    have hstep (k : ℕ) : (k + 1) + n = (k + n) + 1 := add_right_comm k 1 n
    let shifted : towers A := ⟨fun k => (t : ℕ → A) (k + n),
      by
        refine ⟨?_, fun k => ?_⟩
        · simpa using ht
        · change (2 : ℕ) • (t : ℕ → A) ((k + 1) + n) = (t : ℕ → A) (k + n)
          rw [hstep]
          exact t.property.2 (k + n)⟩
    refine ⟨shifted, Subtype.ext (funext fun k => ?_)⟩
    exact eval_smul_shift t k n
  · rintro ⟨s, rfl⟩
    change (2 ^ n : ℕ) • (s : ℕ → A) n = 0
    simpa using (eval_smul_shift s 0 n).trans s.property.1

/-- Coordinate evaluation identifies the quotient by the range of multiplication by 2^n
with the range of the evaluation map. -/
noncomputable def quotientEquiv (A : Type*) [AddCommGroup A] (n : ℕ) :
    (towers A ⧸ (nsmulAddMonoidHom (α := towers A) (2 ^ n)).range) ≃+ (eval A n).range :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_eval A n).symm).trans
    (QuotientAddGroup.quotientKerEquivRange (eval A n))

theorem two_nsmul_injective (A : Type*) [AddCommGroup A] :
    Function.Injective (nsmulAddMonoidHom (α := towers A) 2) := by
  intro s t h
  refine Subtype.ext (funext fun k => ?_)
  have hcoord := congrArg (fun x : towers A => (x : ℕ → A) (k + 1)) h
  change (2 : ℕ) • (s : ℕ → A) (k + 1) = (2 : ℕ) • (t : ℕ → A) (k + 1) at hcoord
  simpa only [s.property.2 k, t.property.2 k] using hcoord

end TateEval

#print axioms TateEval.towers
#print axioms TateEval.eval
#print axioms TateEval.eval_smul_shift
#print axioms TateEval.ker_eval
#print axioms TateEval.quotientEquiv
#print axioms TateEval.two_nsmul_injective
