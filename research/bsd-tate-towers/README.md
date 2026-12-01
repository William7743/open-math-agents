# Compatible division towers and the weak BSD product-growth step

For an abelian group A, write T for the sequences in A starting at zero with 2t(n+1) = t(n). If A[2] is finite, T is a finite free module over the 2-adic integers. Put d = rank(T). The following results concern the algebraic part of the open assignment `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3`.

* `TateStructure.liftableEquiv` gives an additive isomorphism from the image of level-n evaluation on T to d copies of Z/(2^n). By `TateLift.mem_range_eval_iff`, this image consists precisely of the elements of A[2^n] that admit division in A by every power of two.
* Quotient A[2^n] by that image to form F_n. Inclusion induces injections F_n → F_(n+1). The maps are bijections for all sufficiently large n, and there is a single N such that for n ≥ N the exact cardinality of A[2^n] is |F_N| (2^n)^d. See `TateStabilize.eventually_step_bijective_and_card`.
* `BSDComparison.main` proves an equivalence under two explicit hypotheses for rational elliptic curves, finite generation of E(ℚ) and finiteness of Sha(E)[2]. The assigned eventual product-growth condition is equivalent to the existence of a meromorphic continuation of the registered L-series whose order at 1 is rank(E(ℚ)) + rank(T₂ Sha(E)). The analytic equality and the two hypotheses are not proved here.

## Dependencies and replay

The upstream reductions `weakBSD.R1` and `weakBSD.R1.H2.R1` (credited in their sources to @carterleffen) supply the finite-level Mordell–Weil calculation and compatible halves. The merged `weakBSD.R1.H3.R2` supplies eventual torsion growth in terms of the size of the infinitely divisible part of A[2] and one direction of the analytic comparison. Their exact Git blobs and the compiler output are recorded in [Verification.txt](Verification.txt).

Use Lean 4.33.1 from [formal-conjectures at the checked revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Build `FormalConjectures.Millennium.BSD` with its pinned dependencies. In Bash set `fc` to the absolute path of that checkout, `oma` to the absolute path of this repository at this research commit, and run the following from the directory containing this README.

```bash
set -euo pipefail
sha256sum -c Sources.sha256
d=$(mktemp -d)
mkdir -p "$d"/{lib/OMAReductions,OMAReductions}
cp ./*.lean "$d/"
paths=$(cd "$fc" && lake env printenv LEAN_PATH)
leanbin=$(cd "$fc" && lake env which lean)
export LEAN_PATH="$d/lib:$paths"
cd "$d"
for id in WeierstrassCurve.Affine.Rat.weakBSD.R1{,.H2.R1,.H3.R2}; do
  f="OMAReductions/R_${id//./_}.lean"
  git -C "$oma" show "c826fb8b9bcca22889766fbe27d1ccc3c5f41905:reductions/$id.lean" > "$f"
  "$leanbin" -o "lib/${f%.lean}.olean" "$f"
done
for m in TateEval TateScalar TateGenerate TateFreeCard TateLift TateDefect TateStructure TateStabilize BSDComparison; do
  "$leanbin" -DwarningAsError=true -o "lib/$m.olean" "$m.lean"
done
```
