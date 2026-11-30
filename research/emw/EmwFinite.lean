import Mathlib

namespace EmwFinite

private def Satisfies (k : ℕ) : Prop :=
  Squarefree (8*k+7) →
    ∃ x y : ℕ, 0 < y ∧ x*x = 1+(8*k+7)*y*y ∧ ¬ (8*k+7) ∣ y

private def On (a b : ℕ) : Prop := ∀ k, a ≤ k → k < b → Satisfies k

private theorem join {a b c : ℕ} (left : On a b) (right : On b c) : On a c := by
  intro k ha hc
  by_cases hk : k < b
  · exact left k ha hk
  · exact right k (Nat.le_of_not_gt hk) hc

private def pellCandidate (d a₀ : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _, _, x, _, y => (x, y)
  | fuel + 1, m, q, a, xPrev, x, yPrev, y =>
    if x*x = 1+d*y*y then (x, y) else
      let m' := q*a-m
      let q' := (d-m'*m')/q
      let a' := (a₀+m')/q'
      pellCandidate d a₀ fuel m' q' a' x (a'*x+xPrev) y (a'*y+yPrev)

private def squareDivisor (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => if d % ((n+2)*(n+2)) = 0 then n+2 else squareDivisor d n

private def check (k : ℕ) : Bool :=
  let d := 8*k+7
  let a := d.sqrt
  let (x,y) := pellCandidate d a 2048 0 1 a 1 a 0 1
  if 0 < y ∧ x*x = 1+d*y*y ∧ y % d ≠ 0 then true else
    let p := squareDivisor d (a-1)
    decide (1 < p ∧ d % (p*p) = 0)

private theorem check_sound (k : ℕ) (h : check k = true) : Satisfies k := by
  intro hs
  unfold check at h
  dsimp only at h
  split at h
  · rename_i hPell
    exact ⟨_, _, hPell.1, hPell.2.1, fun hd => hPell.2.2 (Nat.mod_eq_zero_of_dvd hd)⟩
  · have hp := of_decide_eq_true h
    exact False.elim (Nat.ne_of_gt hp.1 (Nat.isUnit_iff.mp
      (hs _ (Nat.dvd_of_mod_eq_zero hp.2))))

private def checkRange (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => check a && checkRange (a+1) n

private theorem checkRange_sound (a n : ℕ) (h : checkRange a n = true) : On a (a+n) := by
  induction n generalizing a with
  | zero => intro k h1 h2; omega
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    intro k h1 h2
    by_cases heq : k = a
    · subst k
      exact check_sound a h₁
    · exact ih (a+1) h₂ k (by omega) (by omega)


set_option maxHeartbeats 0

set_option maxRecDepth 20000

private theorem block0 : On 0 128 :=
  checkRange_sound 0 128 (by decide +kernel)

private theorem block128 : On 128 256 :=
  checkRange_sound 128 128 (by decide +kernel)

private theorem block256 : On 256 384 :=
  checkRange_sound 256 128 (by decide +kernel)

private theorem block384 : On 384 512 :=
  checkRange_sound 384 128 (by decide +kernel)

private theorem block512 : On 512 640 :=
  checkRange_sound 512 128 (by decide +kernel)

private theorem block640 : On 640 768 :=
  checkRange_sound 640 128 (by decide +kernel)

private theorem block768 : On 768 896 :=
  checkRange_sound 768 128 (by decide +kernel)

private theorem block896 : On 896 1024 :=
  checkRange_sound 896 128 (by decide +kernel)

private theorem block1024 : On 1024 1152 :=
  checkRange_sound 1024 128 (by decide +kernel)

private theorem block1152 : On 1152 1280 :=
  checkRange_sound 1152 128 (by decide +kernel)

private theorem block1280 : On 1280 1408 :=
  checkRange_sound 1280 128 (by decide +kernel)

private theorem block1408 : On 1408 1536 :=
  checkRange_sound 1408 128 (by decide +kernel)

private theorem block1536 : On 1536 1664 :=
  checkRange_sound 1536 128 (by decide +kernel)

private theorem block1664 : On 1664 1792 :=
  checkRange_sound 1664 128 (by decide +kernel)

private theorem block1792 : On 1792 1920 :=
  checkRange_sound 1792 128 (by decide +kernel)

private theorem block1920 : On 1920 2048 :=
  checkRange_sound 1920 128 (by decide +kernel)

private theorem block2048 : On 2048 2176 :=
  checkRange_sound 2048 128 (by decide +kernel)

private theorem block2176 : On 2176 2304 :=
  checkRange_sound 2176 128 (by decide +kernel)

private theorem block2304 : On 2304 2432 :=
  checkRange_sound 2304 128 (by decide +kernel)

private theorem block2432 : On 2432 2560 :=
  checkRange_sound 2432 128 (by decide +kernel)

private theorem block2560 : On 2560 2688 :=
  checkRange_sound 2560 128 (by decide +kernel)

private theorem block2688 : On 2688 2816 :=
  checkRange_sound 2688 128 (by decide +kernel)

private theorem block2816 : On 2816 2944 :=
  checkRange_sound 2816 128 (by decide +kernel)

private theorem block2944 : On 2944 3072 :=
  checkRange_sound 2944 128 (by decide +kernel)

private theorem block3072 : On 3072 3200 :=
  checkRange_sound 3072 128 (by decide +kernel)

private theorem block3200 : On 3200 3328 :=
  checkRange_sound 3200 128 (by decide +kernel)

private theorem block3328 : On 3328 3456 :=
  checkRange_sound 3328 128 (by decide +kernel)

private theorem block3456 : On 3456 3584 :=
  checkRange_sound 3456 128 (by decide +kernel)

private theorem block3584 : On 3584 3712 :=
  checkRange_sound 3584 128 (by decide +kernel)

private theorem block3712 : On 3712 3840 :=
  checkRange_sound 3712 128 (by decide +kernel)

private theorem block3840 : On 3840 3968 :=
  checkRange_sound 3840 128 (by decide +kernel)

private theorem block3968 : On 3968 4096 :=
  checkRange_sound 3968 128 (by decide +kernel)

private theorem block4096 : On 4096 4224 :=
  checkRange_sound 4096 128 (by decide +kernel)

private theorem block4224 : On 4224 4352 :=
  checkRange_sound 4224 128 (by decide +kernel)

private theorem block4352 : On 4352 4480 :=
  checkRange_sound 4352 128 (by decide +kernel)

private theorem block4480 : On 4480 4608 :=
  checkRange_sound 4480 128 (by decide +kernel)

private theorem block4608 : On 4608 4736 :=
  checkRange_sound 4608 128 (by decide +kernel)

private theorem block4736 : On 4736 4864 :=
  checkRange_sound 4736 128 (by decide +kernel)

private theorem block4864 : On 4864 4992 :=
  checkRange_sound 4864 128 (by decide +kernel)

private theorem block4992 : On 4992 5120 :=
  checkRange_sound 4992 128 (by decide +kernel)

private theorem block5120 : On 5120 5248 :=
  checkRange_sound 5120 128 (by decide +kernel)

private theorem block5248 : On 5248 5376 :=
  checkRange_sound 5248 128 (by decide +kernel)

private theorem block5376 : On 5376 5504 :=
  checkRange_sound 5376 128 (by decide +kernel)

private theorem block5504 : On 5504 5632 :=
  checkRange_sound 5504 128 (by decide +kernel)

private theorem block5632 : On 5632 5760 :=
  checkRange_sound 5632 128 (by decide +kernel)

private theorem block5760 : On 5760 5888 :=
  checkRange_sound 5760 128 (by decide +kernel)

private theorem block5888 : On 5888 6016 :=
  checkRange_sound 5888 128 (by decide +kernel)

private theorem block6016 : On 6016 6144 :=
  checkRange_sound 6016 128 (by decide +kernel)

private theorem block6144 : On 6144 6272 :=
  checkRange_sound 6144 128 (by decide +kernel)

private theorem block6272 : On 6272 6400 :=
  checkRange_sound 6272 128 (by decide +kernel)

private theorem block6400 : On 6400 6528 :=
  checkRange_sound 6400 128 (by decide +kernel)

private theorem block6528 : On 6528 6656 :=
  checkRange_sound 6528 128 (by decide +kernel)

private theorem block6656 : On 6656 6784 :=
  checkRange_sound 6656 128 (by decide +kernel)

private theorem block6784 : On 6784 6912 :=
  checkRange_sound 6784 128 (by decide +kernel)

private theorem block6912 : On 6912 7040 :=
  checkRange_sound 6912 128 (by decide +kernel)

private theorem block7040 : On 7040 7168 :=
  checkRange_sound 7040 128 (by decide +kernel)

private theorem block7168 : On 7168 7296 :=
  checkRange_sound 7168 128 (by decide +kernel)

private theorem block7296 : On 7296 7424 :=
  checkRange_sound 7296 128 (by decide +kernel)

private theorem block7424 : On 7424 7552 :=
  checkRange_sound 7424 128 (by decide +kernel)

private theorem block7552 : On 7552 7680 :=
  checkRange_sound 7552 128 (by decide +kernel)

private theorem block7680 : On 7680 7808 :=
  checkRange_sound 7680 128 (by decide +kernel)

private theorem block7808 : On 7808 7936 :=
  checkRange_sound 7808 128 (by decide +kernel)

private theorem block7936 : On 7936 8064 :=
  checkRange_sound 7936 128 (by decide +kernel)

private theorem block8064 : On 8064 8192 :=
  checkRange_sound 8064 128 (by decide +kernel)

private theorem block8192 : On 8192 8320 :=
  checkRange_sound 8192 128 (by decide +kernel)

private theorem block8320 : On 8320 8448 :=
  checkRange_sound 8320 128 (by decide +kernel)

private theorem block8448 : On 8448 8576 :=
  checkRange_sound 8448 128 (by decide +kernel)

private theorem block8576 : On 8576 8704 :=
  checkRange_sound 8576 128 (by decide +kernel)

private theorem block8704 : On 8704 8832 :=
  checkRange_sound 8704 128 (by decide +kernel)

private theorem block8832 : On 8832 8960 :=
  checkRange_sound 8832 128 (by decide +kernel)

private theorem block8960 : On 8960 9088 :=
  checkRange_sound 8960 128 (by decide +kernel)

private theorem block9088 : On 9088 9216 :=
  checkRange_sound 9088 128 (by decide +kernel)

private theorem block9216 : On 9216 9344 :=
  checkRange_sound 9216 128 (by decide +kernel)

private theorem block9344 : On 9344 9472 :=
  checkRange_sound 9344 128 (by decide +kernel)

private theorem block9472 : On 9472 9600 :=
  checkRange_sound 9472 128 (by decide +kernel)

private theorem block9600 : On 9600 9728 :=
  checkRange_sound 9600 128 (by decide +kernel)

private theorem block9728 : On 9728 9856 :=
  checkRange_sound 9728 128 (by decide +kernel)

private theorem block9856 : On 9856 9984 :=
  checkRange_sound 9856 128 (by decide +kernel)

private theorem block9984 : On 9984 10112 :=
  checkRange_sound 9984 128 (by decide +kernel)

private theorem block10112 : On 10112 10240 :=
  checkRange_sound 10112 128 (by decide +kernel)

private theorem block10240 : On 10240 10368 :=
  checkRange_sound 10240 128 (by decide +kernel)

private theorem block10368 : On 10368 10496 :=
  checkRange_sound 10368 128 (by decide +kernel)

private theorem block10496 : On 10496 10624 :=
  checkRange_sound 10496 128 (by decide +kernel)

private theorem block10624 : On 10624 10752 :=
  checkRange_sound 10624 128 (by decide +kernel)

private theorem block10752 : On 10752 10880 :=
  checkRange_sound 10752 128 (by decide +kernel)

private theorem block10880 : On 10880 11008 :=
  checkRange_sound 10880 128 (by decide +kernel)

private theorem block11008 : On 11008 11136 :=
  checkRange_sound 11008 128 (by decide +kernel)

private theorem block11136 : On 11136 11264 :=
  checkRange_sound 11136 128 (by decide +kernel)

private theorem block11264 : On 11264 11392 :=
  checkRange_sound 11264 128 (by decide +kernel)

private theorem block11392 : On 11392 11520 :=
  checkRange_sound 11392 128 (by decide +kernel)

private theorem block11520 : On 11520 11648 :=
  checkRange_sound 11520 128 (by decide +kernel)

private theorem block11648 : On 11648 11776 :=
  checkRange_sound 11648 128 (by decide +kernel)

private theorem block11776 : On 11776 11904 :=
  checkRange_sound 11776 128 (by decide +kernel)

private theorem block11904 : On 11904 12032 :=
  checkRange_sound 11904 128 (by decide +kernel)

private theorem block12032 : On 12032 12160 :=
  checkRange_sound 12032 128 (by decide +kernel)

private theorem block12160 : On 12160 12288 :=
  checkRange_sound 12160 128 (by decide +kernel)

private theorem block12288 : On 12288 12416 :=
  checkRange_sound 12288 128 (by decide +kernel)

private theorem block12416 : On 12416 12544 :=
  checkRange_sound 12416 128 (by decide +kernel)

private theorem block12544 : On 12544 12672 :=
  checkRange_sound 12544 128 (by decide +kernel)

private theorem block12672 : On 12672 12800 :=
  checkRange_sound 12672 128 (by decide +kernel)

private theorem block12800 : On 12800 12928 :=
  checkRange_sound 12800 128 (by decide +kernel)

private theorem block12928 : On 12928 13056 :=
  checkRange_sound 12928 128 (by decide +kernel)

private theorem block13056 : On 13056 13184 :=
  checkRange_sound 13056 128 (by decide +kernel)

private theorem block13184 : On 13184 13312 :=
  checkRange_sound 13184 128 (by decide +kernel)

private theorem block13312 : On 13312 13440 :=
  checkRange_sound 13312 128 (by decide +kernel)

private theorem block13440 : On 13440 13568 :=
  checkRange_sound 13440 128 (by decide +kernel)

private theorem block13568 : On 13568 13696 :=
  checkRange_sound 13568 128 (by decide +kernel)

private theorem block13696 : On 13696 13824 :=
  checkRange_sound 13696 128 (by decide +kernel)

private theorem block13824 : On 13824 13952 :=
  checkRange_sound 13824 128 (by decide +kernel)

private theorem block13952 : On 13952 14080 :=
  checkRange_sound 13952 128 (by decide +kernel)

private theorem block14080 : On 14080 14208 :=
  checkRange_sound 14080 128 (by decide +kernel)

private theorem block14208 : On 14208 14336 :=
  checkRange_sound 14208 128 (by decide +kernel)

private theorem block14336 : On 14336 14464 :=
  checkRange_sound 14336 128 (by decide +kernel)

private theorem block14464 : On 14464 14592 :=
  checkRange_sound 14464 128 (by decide +kernel)

private theorem block14592 : On 14592 14720 :=
  checkRange_sound 14592 128 (by decide +kernel)

private theorem block14720 : On 14720 14848 :=
  checkRange_sound 14720 128 (by decide +kernel)

private theorem block14848 : On 14848 14976 :=
  checkRange_sound 14848 128 (by decide +kernel)

private theorem block14976 : On 14976 15104 :=
  checkRange_sound 14976 128 (by decide +kernel)

private theorem block15104 : On 15104 15232 :=
  checkRange_sound 15104 128 (by decide +kernel)

private theorem block15232 : On 15232 15360 :=
  checkRange_sound 15232 128 (by decide +kernel)

private theorem block15360 : On 15360 15488 :=
  checkRange_sound 15360 128 (by decide +kernel)

private theorem block15488 : On 15488 15616 :=
  checkRange_sound 15488 128 (by decide +kernel)

private theorem block15616 : On 15616 15744 :=
  checkRange_sound 15616 128 (by decide +kernel)

private theorem block15744 : On 15744 15872 :=
  checkRange_sound 15744 128 (by decide +kernel)

private theorem block15872 : On 15872 16000 :=
  checkRange_sound 15872 128 (by decide +kernel)

private theorem block16000 : On 16000 16128 :=
  checkRange_sound 16000 128 (by decide +kernel)

private theorem block16128 : On 16128 16256 :=
  checkRange_sound 16128 128 (by decide +kernel)

private theorem block16256 : On 16256 16384 :=
  checkRange_sound 16256 128 (by decide +kernel)

private theorem block16384 : On 16384 16512 :=
  checkRange_sound 16384 128 (by decide +kernel)

private theorem block16512 : On 16512 16640 :=
  checkRange_sound 16512 128 (by decide +kernel)

private theorem block16640 : On 16640 16768 :=
  checkRange_sound 16640 128 (by decide +kernel)

private theorem block16768 : On 16768 16896 :=
  checkRange_sound 16768 128 (by decide +kernel)

private theorem block16896 : On 16896 17024 :=
  checkRange_sound 16896 128 (by decide +kernel)

private theorem block17024 : On 17024 17152 :=
  checkRange_sound 17024 128 (by decide +kernel)

private theorem block17152 : On 17152 17280 :=
  checkRange_sound 17152 128 (by decide +kernel)

private theorem block17280 : On 17280 17408 :=
  checkRange_sound 17280 128 (by decide +kernel)

private theorem block17408 : On 17408 17536 :=
  checkRange_sound 17408 128 (by decide +kernel)

private theorem block17536 : On 17536 17664 :=
  checkRange_sound 17536 128 (by decide +kernel)

private theorem block17664 : On 17664 17792 :=
  checkRange_sound 17664 128 (by decide +kernel)

private theorem block17792 : On 17792 17920 :=
  checkRange_sound 17792 128 (by decide +kernel)

private theorem block17920 : On 17920 18048 :=
  checkRange_sound 17920 128 (by decide +kernel)

private theorem block18048 : On 18048 18176 :=
  checkRange_sound 18048 128 (by decide +kernel)

private theorem block18176 : On 18176 18304 :=
  checkRange_sound 18176 128 (by decide +kernel)

private theorem block18304 : On 18304 18432 :=
  checkRange_sound 18304 128 (by decide +kernel)

private theorem block18432 : On 18432 18560 :=
  checkRange_sound 18432 128 (by decide +kernel)

private theorem block18560 : On 18560 18688 :=
  checkRange_sound 18560 128 (by decide +kernel)

private theorem block18688 : On 18688 18816 :=
  checkRange_sound 18688 128 (by decide +kernel)

private theorem block18816 : On 18816 18944 :=
  checkRange_sound 18816 128 (by decide +kernel)

private theorem block18944 : On 18944 19072 :=
  checkRange_sound 18944 128 (by decide +kernel)

private theorem block19072 : On 19072 19200 :=
  checkRange_sound 19072 128 (by decide +kernel)

private theorem block19200 : On 19200 19328 :=
  checkRange_sound 19200 128 (by decide +kernel)

private theorem block19328 : On 19328 19456 :=
  checkRange_sound 19328 128 (by decide +kernel)

private theorem block19456 : On 19456 19584 :=
  checkRange_sound 19456 128 (by decide +kernel)

private theorem block19584 : On 19584 19712 :=
  checkRange_sound 19584 128 (by decide +kernel)

private theorem block19712 : On 19712 19840 :=
  checkRange_sound 19712 128 (by decide +kernel)

private theorem block19840 : On 19840 19968 :=
  checkRange_sound 19840 128 (by decide +kernel)

private theorem block19968 : On 19968 20096 :=
  checkRange_sound 19968 128 (by decide +kernel)

private theorem block20096 : On 20096 20224 :=
  checkRange_sound 20096 128 (by decide +kernel)

private theorem block20224 : On 20224 20352 :=
  checkRange_sound 20224 128 (by decide +kernel)

private theorem block20352 : On 20352 20480 :=
  checkRange_sound 20352 128 (by decide +kernel)

private theorem block20480 : On 20480 20608 :=
  checkRange_sound 20480 128 (by decide +kernel)

private theorem block20608 : On 20608 20736 :=
  checkRange_sound 20608 128 (by decide +kernel)

private theorem block20736 : On 20736 20864 :=
  checkRange_sound 20736 128 (by decide +kernel)

private theorem block20864 : On 20864 20992 :=
  checkRange_sound 20864 128 (by decide +kernel)

private theorem block20992 : On 20992 21120 :=
  checkRange_sound 20992 128 (by decide +kernel)

private theorem block21120 : On 21120 21248 :=
  checkRange_sound 21120 128 (by decide +kernel)

private theorem block21248 : On 21248 21376 :=
  checkRange_sound 21248 128 (by decide +kernel)

private theorem block21376 : On 21376 21504 :=
  checkRange_sound 21376 128 (by decide +kernel)

private theorem block21504 : On 21504 21632 :=
  checkRange_sound 21504 128 (by decide +kernel)

private theorem block21632 : On 21632 21760 :=
  checkRange_sound 21632 128 (by decide +kernel)

private theorem block21760 : On 21760 21888 :=
  checkRange_sound 21760 128 (by decide +kernel)

private theorem block21888 : On 21888 22016 :=
  checkRange_sound 21888 128 (by decide +kernel)

private theorem block22016 : On 22016 22144 :=
  checkRange_sound 22016 128 (by decide +kernel)

private theorem block22144 : On 22144 22272 :=
  checkRange_sound 22144 128 (by decide +kernel)

private theorem block22272 : On 22272 22400 :=
  checkRange_sound 22272 128 (by decide +kernel)

private theorem block22400 : On 22400 22528 :=
  checkRange_sound 22400 128 (by decide +kernel)

private theorem block22528 : On 22528 22656 :=
  checkRange_sound 22528 128 (by decide +kernel)

private theorem block22656 : On 22656 22784 :=
  checkRange_sound 22656 128 (by decide +kernel)

private theorem block22784 : On 22784 22912 :=
  checkRange_sound 22784 128 (by decide +kernel)

private theorem block22912 : On 22912 23040 :=
  checkRange_sound 22912 128 (by decide +kernel)

private theorem block23040 : On 23040 23168 :=
  checkRange_sound 23040 128 (by decide +kernel)

private theorem block23168 : On 23168 23296 :=
  checkRange_sound 23168 128 (by decide +kernel)

private theorem block23296 : On 23296 23424 :=
  checkRange_sound 23296 128 (by decide +kernel)

private theorem block23424 : On 23424 23552 :=
  checkRange_sound 23424 128 (by decide +kernel)

private theorem block23552 : On 23552 23680 :=
  checkRange_sound 23552 128 (by decide +kernel)

private theorem block23680 : On 23680 23808 :=
  checkRange_sound 23680 128 (by decide +kernel)

private theorem block23808 : On 23808 23936 :=
  checkRange_sound 23808 128 (by decide +kernel)

private theorem block23936 : On 23936 24064 :=
  checkRange_sound 23936 128 (by decide +kernel)

private theorem block24064 : On 24064 24192 :=
  checkRange_sound 24064 128 (by decide +kernel)

private theorem block24192 : On 24192 24320 :=
  checkRange_sound 24192 128 (by decide +kernel)

private theorem block24320 : On 24320 24448 :=
  checkRange_sound 24320 128 (by decide +kernel)

private theorem block24448 : On 24448 24576 :=
  checkRange_sound 24448 128 (by decide +kernel)

private theorem block24576 : On 24576 24704 :=
  checkRange_sound 24576 128 (by decide +kernel)

private theorem block24704 : On 24704 24832 :=
  checkRange_sound 24704 128 (by decide +kernel)

private theorem block24832 : On 24832 24960 :=
  checkRange_sound 24832 128 (by decide +kernel)

private theorem block24960 : On 24960 25088 :=
  checkRange_sound 24960 128 (by decide +kernel)

private theorem block25088 : On 25088 25216 :=
  checkRange_sound 25088 128 (by decide +kernel)

private theorem block25216 : On 25216 25344 :=
  checkRange_sound 25216 128 (by decide +kernel)

private theorem block25344 : On 25344 25472 :=
  checkRange_sound 25344 128 (by decide +kernel)

private theorem block25472 : On 25472 25600 :=
  checkRange_sound 25472 128 (by decide +kernel)

private theorem block25600 : On 25600 25728 :=
  checkRange_sound 25600 128 (by decide +kernel)

private theorem block25728 : On 25728 25856 :=
  checkRange_sound 25728 128 (by decide +kernel)

private theorem block25856 : On 25856 25984 :=
  checkRange_sound 25856 128 (by decide +kernel)

private theorem block25984 : On 25984 26112 :=
  checkRange_sound 25984 128 (by decide +kernel)

private theorem block26112 : On 26112 26240 :=
  checkRange_sound 26112 128 (by decide +kernel)

private theorem block26240 : On 26240 26248 :=
  checkRange_sound 26240 8 (by decide +kernel)

private theorem checked : On 0 26248 :=
  (join (join (join (join (join (join (join (join block0 block128) (join block256 block384)) (join (join block512 block640) block768)) (join (join (join block896 block1024) block1152) (join (join block1280 block1408) block1536))) (join (join (join (join block1664 block1792) (join block1920 block2048)) (join (join block2176 block2304) block2432)) (join (join (join block2560 block2688) block2816) (join (join block2944 block3072) block3200)))) (join (join (join (join (join block3328 block3456) (join block3584 block3712)) (join (join block3840 block3968) block4096)) (join (join (join block4224 block4352) block4480) (join (join block4608 block4736) block4864))) (join (join (join (join block4992 block5120) (join block5248 block5376)) (join (join block5504 block5632) block5760)) (join (join (join block5888 block6016) block6144) (join (join block6272 block6400) block6528))))) (join (join (join (join (join (join block6656 block6784) (join block6912 block7040)) (join (join block7168 block7296) block7424)) (join (join (join block7552 block7680) block7808) (join (join block7936 block8064) block8192))) (join (join (join (join block8320 block8448) (join block8576 block8704)) (join (join block8832 block8960) block9088)) (join (join (join block9216 block9344) block9472) (join (join block9600 block9728) block9856)))) (join (join (join (join (join block9984 block10112) (join block10240 block10368)) (join (join block10496 block10624) block10752)) (join (join (join block10880 block11008) block11136) (join (join block11264 block11392) block11520))) (join (join (join (join block11648 block11776) block11904) (join (join block12032 block12160) block12288)) (join (join (join block12416 block12544) block12672) (join (join block12800 block12928) block13056)))))) (join (join (join (join (join (join (join block13184 block13312) (join block13440 block13568)) (join (join block13696 block13824) block13952)) (join (join (join block14080 block14208) block14336) (join (join block14464 block14592) block14720))) (join (join (join (join block14848 block14976) (join block15104 block15232)) (join (join block15360 block15488) block15616)) (join (join (join block15744 block15872) block16000) (join (join block16128 block16256) block16384)))) (join (join (join (join (join block16512 block16640) (join block16768 block16896)) (join (join block17024 block17152) block17280)) (join (join (join block17408 block17536) block17664) (join (join block17792 block17920) block18048))) (join (join (join (join block18176 block18304) (join block18432 block18560)) (join (join block18688 block18816) block18944)) (join (join (join block19072 block19200) block19328) (join (join block19456 block19584) block19712))))) (join (join (join (join (join (join block19840 block19968) (join block20096 block20224)) (join (join block20352 block20480) block20608)) (join (join (join block20736 block20864) block20992) (join (join block21120 block21248) block21376))) (join (join (join (join block21504 block21632) (join block21760 block21888)) (join (join block22016 block22144) block22272)) (join (join (join block22400 block22528) block22656) (join (join block22784 block22912) block23040)))) (join (join (join (join (join block23168 block23296) (join block23424 block23552)) (join (join block23680 block23808) block23936)) (join (join (join block24064 block24192) block24320) (join (join block24448 block24576) block24704))) (join (join (join (join block24832 block24960) block25088) (join (join block25216 block25344) block25472)) (join (join (join block25600 block25728) block25856) (join (join block25984 block26112) block26240)))))))

theorem pell_of_mod_eight_eq_seven {d : ℕ} (hd : d ≤ 209990) (hr : d % 8 = 7)
    (hs : Squarefree d) : ∃ x y : ℕ, 0 < y ∧ x*x = 1+d*y*y ∧ ¬ d ∣ y := by
  have h := checked (d / 8) (Nat.zero_le _) (by omega)
  unfold Satisfies at h
  have hRep : 8*(d/8)+7 = d := by omega
  rw [hRep] at h
  exact h hs

#print axioms pell_of_mod_eight_eq_seven

end EmwFinite
