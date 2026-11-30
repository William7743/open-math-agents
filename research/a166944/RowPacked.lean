import RowCount

/-! Certificates for skipping intervals of unit increments. -/

namespace OeisA166944

def rowUnitCert (t u : ℕ) (evenFactors oddFactors : List ℕ) : Bool :=
  (evenFactors.all fun p => decide (t / (2 * p) = u / (2 * p))) &&
  (oddFactors.all fun p => decide ((t - 2 + p) / (2 * p) = (u - 2 + p) / (2 * p)))

private theorem noMultiple {l x u m : ℕ} (hm : 0 < m) (hl : l < x) (hu : x ≤ u)
    (hq : l / m = u / m) : ¬ m ∣ x := by
  rintro ⟨q, rfl⟩
  have h₁ : l / m < q := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [Nat.mul_comm] using hl)
  have h₂ : q ≤ u / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa [Nat.mul_comm] using hu)
  omega

private theorem twoMulDvd {p x : ℕ} (hp : p % 2 = 1) (hx : x % 2 = 0)
    (hd : p ∣ x) : 2 * p ∣ x := by
  obtain ⟨q, rfl⟩ := hd
  rw [Nat.mul_mod, hp, one_mul, Nat.mod_mod] at hx
  refine ⟨q / 2, ?_⟩
  calc
    p * q = p * (2 * (q / 2)) := by congr 1; omega
    _ = (2 * p) * (q / 2) := by ac_rfl

private theorem memOfDvdProd {p : ℕ} (hp : p.Prime) (f : List ℕ)
    (hf : ∀ q ∈ f, Nat.Prime q) (h : p ∣ f.prod) : p ∈ f := by
  induction f with
  | nil => simp [hp.ne_one] at h
  | cons q f ih =>
    rcases hp.dvd_mul.mp (show p ∣ q * f.prod from h) with hq | ht
    · have hEq : p = q := ((Nat.dvd_prime (hf q (by simp))).mp hq).resolve_left hp.ne_one
      simp [hEq]
    · exact List.mem_cons_of_mem _ (ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) ht)

private theorem unitOfCert {t u n c : ℕ} {ef ofa : List ℕ}
    (ht : 2 ≤ t) (hn : t < n) (hu : n ≤ u) (hc : 2 ≤ c) (hce : c % 2 = 0)
    (he : ef.prod = c - 1) (ho : ofa.prod = c + 1)
    (hpe : ∀ p ∈ ef, p.Prime) (hpo : ∀ p ∈ ofa, p.Prime)
    (hcert : rowUnitCert t u ef ofa = true) :
    Nat.gcd (if n % 2 = 0 then n else n - 2) (n - 1 + c) = 1 := by
  have cert : (∀ p ∈ ef, t / (2 * p) = u / (2 * p)) ∧
      (∀ p ∈ ofa, (t - 2 + p) / (2 * p) = (u - 2 + p) / (2 * p)) := by
    simpa only [rowUnitCert, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using hcert
  have oddFactor {p x : ℕ} (hp : p ∣ x) (hx : x % 2 = 1) : p % 2 = 1 := by
    obtain ⟨q, rfl⟩ := hp
    rw [Nat.mul_mod] at hx
    by_contra h
    have hz : p % 2 = 0 := by omega
    simp [hz] at hx
  by_cases hne : n % 2 = 0
  · rw [if_pos hne, show n - 1 + c = (c - 1) + n by omega, Nat.gcd_add_self_right]
    by_contra hg
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
    have hpn := hpg.trans (Nat.gcd_dvd_left n (c - 1))
    have hpc := hpg.trans (Nat.gcd_dvd_right n (c - 1))
    have hm := memOfDvdProd hp ef hpe (he ▸ hpc)
    have hq := cert.1 p hm
    exact noMultiple (Nat.mul_pos (by decide) hp.pos) hn hu hq
      (twoMulDvd (oddFactor hpc (by omega)) hne hpn)
  · rw [if_neg hne, show n - 1 + c = (c + 1) + (n - 2) by omega, Nat.gcd_add_self_right]
    by_contra hg
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
    have hpn := hpg.trans (Nat.gcd_dvd_left (n - 2) (c + 1))
    have hpc := hpg.trans (Nat.gcd_dvd_right (n - 2) (c + 1))
    have hm := memOfDvdProd hp ofa hpo (ho ▸ hpc)
    have hq := cert.2 p hm
    have hodd := oddFactor hpc (by omega)
    exact noMultiple (Nat.mul_pos (by decide) hp.pos) (by omega : t - 2 + p < n - 2 + p)
      (by omega : n - 2 + p ≤ u - 2 + p) hq
      (twoMulDvd hodd (by omega) (dvd_add hpn dvd_rfl))

theorem rowState_skip (r k len c count : ℕ) (evenFactors oddFactors : List ℕ)
    (hc : 2 ≤ c) (hce : c % 2 = 0)
    (he : evenFactors.prod = c - 1) (ho : oddFactors.prod = c + 1)
    (hpe : ∀ p ∈ evenFactors, p.Prime) (hpo : ∀ p ∈ oddFactors, p.Prime)
    (hstate : rowState r k = (c, count))
    (hcert : rowUnitCert (r + 2 + k) (r + 2 + k + len) evenFactors oddFactors = true) :
    rowState r (k + len) = (c, count) := by
  suffices h : ∀ j ≤ len, rowState r (k + j) = (c, count) from h len le_rfl
  intro j
  induction j with
  | zero => simpa using hstate
  | succ j ih =>
    intro hj
    let n := r + 2 + (k + j) + 1
    let g := fun s : ℕ × ℕ => Nat.gcd (if n % 2 = 0 then n else n - 2)
      (r + 2 + (k + j) + s.1)
    change ((rowState r (k + j)).1 + (g (rowState r (k + j)) - 1),
      (rowState r (k + j)).2 + if 1 < g (rowState r (k + j)) ∧ n % 2 ≠ 0 then 1 else 0) =
      (c, count)
    rw [ih (by omega)]
    have hg : g (c, count) = 1 := by
      have h := unitOfCert (c := c) (n := n) (by omega) (by dsimp [n]; omega)
        (by dsimp [n]; omega) hc hce he ho hpe hpo hcert
      simpa [g, n] using h
    simp [hg]

end OeisA166944


