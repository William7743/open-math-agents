"""Generate a checked A068192 prefix. Python and SymPy only search for witnesses."""
import argparse
from math import prod
from pathlib import Path

from sympy import factorint


class Prefix:
    def __init__(self):
        self.certificates = {}
        self.lemmas = []

    @staticmethod
    def membership(values, proofs):
        if len(values) == 1:
            return [
                "    intro q hq",
                "    have eq : q = " + str(values[0]) + " := by simpa using hq",
                "    subst q",
                "    exact " + proofs[0],
            ]
        return [
            "    intro q hq",
            "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq",
            "    rcases hq with " + " | ".join("rfl" for _ in values),
            *["    · exact " + proof for proof in proofs],
        ]

    def prime(self, n):
        if n < 1000:
            return f"(by norm_num : Nat.Prime {n})"
        if n in self.certificates:
            return self.certificates[n]
        factors = factorint(n - 1)
        values = [int(q) for q, exponent in sorted(factors.items()) for _ in range(exponent)]
        if not values or prod(values) != n - 1:
            raise ValueError(f"Incorrect factorization of {n - 1}")
        subproofs = [self.prime(q) for q in values]
        witness = next(
            (b for b in range(2, 10000)
             if pow(b, n - 1, n) == 1
             and all(pow(b, (n - 1) // q, n) != 1 for q in factors)),
            None,
        )
        if witness is None:
            raise ValueError(f"No Lucas witness found for {n}")
        name = f"cert_prime_{n}"
        self.lemmas.extend([
            f"private theorem {name} : Nat.Prime {n} := by",
            f"  refine prefix_lucas (p := {n}) (b := {witness}) (k := {(n - 1).bit_length()})",
            f"    (by decide) (by decide) {values} (by decide) ?_ (by decide) ?_",
            "  ·", *self.membership(values, subproofs),
            "  ·", *self.membership(values, ["(by decide)"] * len(values)),
            "",
        ])
        self.certificates[n] = name
        return name

    def row(self, n, previous, f, term):
        p = f - term
        prime = self.prime(p)
        pairs = []
        for j, candidate in enumerate(range(p + 1, f - 1)):
            factors = factorint(candidate, limit=1000)
            divisor = next((int(q) for q in factors if 1 < q < candidate), None)
            if divisor is None:
                factors = factorint(candidate)
                divisor = next((int(q) for q in factors if 1 < q < candidate), None)
            if divisor is None:
                raise ValueError(f"No composite witness at row {n}, offset {j}: {candidate}")
            pairs.append((divisor, candidate // divisor))
        self.lemmas.extend([
            f"private theorem row_{n} : PrefixRow {n} {term} {f * term} := by",
            f"  refine prefix_step ({previous}) (by decide) {prime} ?_ (by decide) (by decide)",
            "  exact prefix_gap [",
            *[f"    {pair}{',' if i + 1 < len(pairs) else ''}" for i, pair in enumerate(pairs)],
            "  ] (by decide) (by decide)",
            "",
        ])
        return f"row_{n}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", required=True, type=int)
    parser.add_argument('--output', type=Path, default=Path(__file__).with_name('Prefix.lean'))
    parser.add_argument('--after', type=int, default=0, help='Extend the checked Prefix module')
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    table = [tuple(map(int, line.split())) for line in
             (directory / "oeis-table.txt").read_text(encoding="ascii").splitlines() if line.strip()]
    if not 1 <= args.rows <= len(table):
        parser.error(f"Choose between 1 and {len(table)} rows")
    rows = table[:args.rows]
    if rows[0] != (1, 2) or [i for i, _ in rows] != list(range(1, args.rows + 1)):
        raise ValueError("Expected consecutive one-based OEIS rows starting at (1, 2)")
    prefix = Prefix()
    if args.after:
        if not 1 <= args.after < args.rows:
            parser.error("--after must be between 1 and the requested row count minus one")
        if args.output.name == "Prefix.lean":
            parser.error("Use --output PrefixMore.lean with --after to preserve the base module")
        f = 4 * prod(term for _, term in rows[:args.after])
        names = ["prefix_seed"]
        previous_term = rows[args.after - 1][1]
        prefix.lemmas.extend([
            f"private theorem prefix_seed : PrefixRow {args.after - 1} {previous_term} {f} := by",
            f"  refine ⟨aSeq_eq_prefixTerms (n := {args.after - 1}) (by decide), ?_⟩",
            f"  have h : (∏ i : Fin {args.after}, aSeq i.1) =",
            f"      ∏ i : Fin {args.after}, prefixTerms[i.1]'(i.2) := by",
            "    exact Finset.prod_congr rfl (fun i _ => aSeq_eq_prefixTerms i.2)",
            "  exact Eq.trans (congrArg (4 * ·) h) (by decide)",
            "",
        ])
        new_rows = rows[args.after:]
    else:
        f = 8
        names = ["prefix_zero"]
        new_rows = rows[1:]
    for index, term in new_rows:
        names.append(prefix.row(index - 1, names[-1], f, term))
        f *= term
        print(f"Generated row {index} ({len(str(f))} product digits)", flush=True)
    if args.after:
        lines = [
            "-- Generated by prefix_generate.py, extending the checked Prefix module.",
            "import Prefix",
            "",
            "namespace OMA.S_oeis_a068192",
            "",
            "set_option maxHeartbeats 1000000",
            "set_option maxRecDepth 4096",
            "",
            *prefix.lemmas,
            f"def prefixTermsMore : List ℕ := prefixTerms ++ {[term for _, term in new_rows]}",
            "",
            "theorem aSeq_eq_prefixTermsMore {n : ℕ} (hn : n < prefixTermsMore.length) :",
            "    aSeq n = prefixTermsMore[n] := by",
            f"  change n < {args.rows} at hn",
            f"  by_cases hsmall : n < {args.after}",
            "  · exact (aSeq_eq_prefixTerms hsmall).trans (List.getElem_append_left hsmall).symm",
            "  · interval_cases n",
            *[f"    · exact {name}.1" for name in names[1:]],
            "",
            f"theorem aSeq_prime_prefix_more {{n : ℕ}} (hn : n < {args.rows}) : Nat.Prime (aSeq n) := by",
            f"  by_cases hsmall : n < {args.after}",
            "  · exact aSeq_prime_prefix hsmall",
            "  · interval_cases n",
            *[f"    · rw [{name}.1]; norm_num" for name in names[1:]],
            "",
            "#print axioms aSeq_eq_prefixTermsMore",
            "#print axioms aSeq_prime_prefix_more",
            "",
            "end OMA.S_oeis_a068192",
            "",
        ]
        args.output.write_text("\n".join(lines), encoding="utf-8", newline="\n")
        return
    terms = [term for _, term in rows]
    lines = [
        "-- Generated by prefix_generate.py from the local OEIS table and arithmetic witnesses.",
        "import PrefixBase",
        "",
        "namespace OMA.S_oeis_a068192",
        "",
        "set_option maxHeartbeats 1000000",
        "set_option maxRecDepth 4096",
        "",
        *prefix.lemmas,
        f"def prefixTerms : List ℕ := {terms}",
        "",
        "theorem aSeq_eq_prefixTerms {n : ℕ} (hn : n < prefixTerms.length) :",
        "    aSeq n = prefixTerms[n] := by",
        f"  change n < {args.rows} at hn",
        "  interval_cases n",
        *[f"  · exact {name}.1" for name in names],
        "",
        f"theorem aSeq_prime_prefix {{n : ℕ}} (hn : n < {args.rows}) : Nat.Prime (aSeq n) := by",
        "  interval_cases n",
        *[f"  · rw [{name}.1]; norm_num" for name in names],
        "",
        "#print axioms aSeq_eq_prefixTerms",
        "#print axioms aSeq_prime_prefix",
        "",
        "end OMA.S_oeis_a068192",
        "",
    ]
    args.output.write_text("\n".join(lines), encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
