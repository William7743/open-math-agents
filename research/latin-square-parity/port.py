from pathlib import Path
import re

names = {
    "ite_eq_left": "if_pos",
    "ite_eq_right": "if_neg",
    "dite_eq_left": "dif_pos",
    "dite_eq_right": "dif_neg",
    "ite_eq_left_of_eq_true": "ite_cond_eq_true",
    "ite_eq_right_of_eq_false": "ite_cond_eq_false",
    "dite_eq_left_of_eq_true": "dite_cond_eq_true",
    "dite_eq_right_of_eq_false": "dite_cond_eq_false",
}
pattern = re.compile(r"\b(" + "|".join(names) + r")\b")
for directory in ("AlonTarsiOrders", "Common"):
    for path in Path(directory).glob("*.lean"):
        source = path.read_text(encoding="utf-8")
        updated = pattern.sub(lambda match: names[match.group()], source)
        if path.stem == "ClassificationEGF":
            updated = updated.replace("d⁄dX (egf (permSum w))", "PowerSeries.derivative A (egf (permSum w))")
            updated = updated.replace("d⁄dX F", "PowerSeries.derivative A F")
            updated = updated.replace("d⁄dX H", "PowerSeries.derivative A H")
            updated = updated.replace("d⁄dX (F - H)", "PowerSeries.derivative A (F - H)")
            updated = updated.replace("d⁄dX (egf fun n", "PowerSeries.derivative ℚ (egf fun n")
        if path.stem == "ClassificationGF":
            updated = updated.replace("d⁄dX", "(PowerSeries.derivative ℚ)")
            for argument in ("(ι f)", "(1 + ι Gm"):
                updated = updated.replace("(PowerSeries.derivative ℚ) " + argument,
                                          "(PowerSeries.derivative LA) " + argument)
            updated = re.sub(r"(theorem derivLA_mul[^\n]+)", lambda match:
                             match.group().replace("PowerSeries.derivative ℚ", "PowerSeries.derivative LA"),
                             updated)
        if path.stem == "SignCancellation":
            updated = updated.replace("  simp only [ite_true]\n  simp_rw [hw,", "  simp only [if_pos True.intro]\n  simp_rw [hw,")
        if path.stem == "PairingAlgebra":
            updated = updated.replace("X, monomial_mul_monomial, one_mul", "X, monomial_mul, one_mul")
        if path.stem == "LadderSum":
            updated = updated.replace(
                "      convert (tupleDeg_le σ v).trans (by omega : k ≤ n - 2) using 2\n"
                "      convert card_out_tupleArcSet hσ' v)",
                "      rw [card_out_tupleArcSet hσ' v]\n"
                "      exact (tupleDeg_le σ v).trans (by omega : k ≤ n - 2))",
            )
        if path.stem == "LadderReduction":
            updated = updated.replace(
                "  exact (mul_dvd_mul_iff_left hp0).1 (by convert h1 using 1; ring)",
                "  rw [show -((p : ℤ) * c) - (p : ℤ) * V = (p : ℤ) * (-c - V) by ring] at h1\n"
                "  exact (mul_dvd_mul_iff_left hp0).1 h1",
            )
        if updated != source:
            path.write_text(updated, encoding="utf-8")
