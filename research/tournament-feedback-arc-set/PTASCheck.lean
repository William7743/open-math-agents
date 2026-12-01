import PTASExample

namespace PTASCheck
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments

private def graph (mask : ℕ) (u v : Fin 5) : Bool :=
  if u < v then mask.testBit (v.val * (v.val - 1) / 2 + u.val)
  else if v < u then !mask.testBit (u.val * (u.val - 1) / 2 + v.val) else false

/-- Counts of strict moves and the sum of final costs over the 1024 labeled tournaments. -/
def scan : Array ℕ × ℕ := Id.run do
  let mut moves := Array.replicate 5 0
  let mut total := 0
  for mask in [:1024] do
    let adj := graph mask
    let (ranking, count) := PTASLocal.optimize adj
    moves := moves.modify count (· + 1)
    total := total + cost adj ranking
  return (moves, total)

#eval scan
end PTASCheck
