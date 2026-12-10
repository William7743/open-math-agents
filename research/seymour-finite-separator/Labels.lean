import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.WellQuasiOrder

namespace MinorLabels

structure Colored (k : ℕ) where
  n : ℕ
  graph : SimpleGraph (Fin n)
  label : Fin n → Fin k

def Model {k : ℕ} (A B : Colored k) : Prop :=
  ∃ M : Fin A.n → Set (Fin B.n),
    (∀ x, (B.graph.induce (M x)).Connected) ∧
    (Pairwise fun x y => Disjoint (M x) (M y)) ∧
    (∀ x y, A.graph.Adj x y → ∃ u ∈ M x, ∃ v ∈ M y, B.graph.Adj u v) ∧
    ∀ x, ∃ u ∈ M x, B.label u = A.label x

end MinorLabels

