import CensusToDescent
import Order27Bound

/-! The only remaining mathematical premise on the catalogue route is coverage up to rooted graph isomorphism. -/

theorem RamseyCensus.ramsey_of_census (complete : RamseyCensus.CensusCovers) :
    RamseyNumbers.IsGraphRamsey 28 3 8 :=
  RamseyCensus.ramsey_of_coverage OMA.solution complete

#print axioms RamseyCensus.ramsey_of_census

