# A real-time criterion for the lower Yang–Mills spectral gap

For a given continuum hierarchy satisfying the assumptions in the assigned step, the Lean proof characterizes a lower spectral gap by two bounded-time autocorrelation estimates. The two estimates remain open. The existence of a continuum theory and a finite cutoff with nonzero positive-energy spectrum are separate questions. [Assigned step](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2) · [Submission receipt](https://lefttosolve.com/r/80144)

## The two tests

Let Ω denote the normalized vacuum and U(t) pure time translation. In each test the desired inequality is

$$\operatorname{Re}\langle v,U(t)v\rangle \leq \tfrac12\lVert v\rVert^2.$$

- For each finite linear combination u of singly smeared fields applied to Ω, take v = u − ⟨Ω,u⟩Ω. The first estimate asks for a common R > 0 so that each such v has a witness time in [0,R].
- For every v orthogonal to Ω and to every singly smeared field vector, the second estimate asks for a witness time in [0,S] with a common S > 0.

Each bound can depend on the hierarchy. Witness times can depend on individual vectors, and later revivals of the autocorrelation are allowed.

## Quantitative equivalence

If the projections for energies in (0,a) vanish with a > 0, both tests hold with R = S = 4/a. Vacuum uniqueness and the spectrum condition force every vacuum-orthogonal vector's diagonal measure to be supported at energies at least a. Integrating cos(Et) on the time interval gives sin(4E/a)/E ≤ 1/a. Fubini's theorem then gives the desired witness time.

Conversely, if both tests hold, every band (0,a) with a > 0 and a max(R,S) ≤ 1/2 has zero projection. The proof first establishes that translations preserve the closed single-field span. Uniqueness of characteristic functions and polarization show that every spectral projection preserves this subspace. The cutoff time interval is compact, so the finite-span test extends to the closure. A vector in the low-energy band retains at least three quarters of its initial real autocorrelation throughout either interval. The two tests therefore force the projected vector to vanish on each orthogonal summand.

## Verification and attribution

The checker accepted the reduction under Lean 4.33.1. The separate axiom audit covers all 17 lemmas and theorems, including both implications. The zero-momentum argument adapts Efim S. Markov's vacuum-collapse proof. [Lean source](../../reductions/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.lean) · [Audit](audit-axioms.txt) · [Checker verdict](verdict.json) · [Prior proof](../../proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H1.lean)

