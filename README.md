# An unbounded gap for signed Littlewood–Offord sums

[**Nicholas Beauchamp**](https://orcid.org/0009-0003-4940-3863) · Research preprint · 18 December 2026 · [Version 1](https://github.com/OneMoreCupOfCoffee/signed-sums/releases/tag/v1)

[Read the paper](paper/signed-sums.pdf) · [TeX source](paper/main.tex) · [Lean supplement](https://github.com/OneMoreCupOfCoffee/signed-sums/releases/download/v1/signed-sums-lean-supplement.zip) · [Reproduction guide](REPRODUCTION.md)

## When can signs lose?

Choose three numbers independently and uniformly, with replacement, from **{0, 4, 8, 15, 16, 17, 30}**. Of the 343 ordered triples, 17 satisfy $X+Y=2Z$. Even if we choose the three signs and target to maximize the number of matches, no signed sum has more than 16 matches at a single target.

This refutes [Conjecture 1 of Juškevičius and Kurauskas, §5, page 18](https://arxiv.org/pdf/1912.08770v2#page=18) for three summands in one dimension. The comparison keeps the same law on both sides.

## How a one-triple difference grows

Use the seven numbers as base-256 digits. Choose each of the three numbers uniformly from all words of length $m$ in these digits, allowing leading zeroes. A scalar output fixes every output digit, even after applying the signed or midpoint form. This gives the exact probabilities

$$
\Pr(X+Y=2Z)=(17/343)^m,\qquad
\max_{w\in\{-1,1\}^3,\ t\in\mathbb Z}\Pr(w_1X+w_2Y+w_3Z=t)=(16/343)^m.
$$

Their ratio grows as $(17/16)^m$. The number of draws stays three and the law changes with $m$. Both probabilities tend to zero. This argument does not address the distinct comparison in Conjecture 2.

## What to check

Start with [the formal statement](odd/review/Question.lean), [the proof of the counterexample](odd/review/Seal.lean) and [the combined result](odd/powers/Joint.lean). Lean proves the exact counts at every encoding length and separation for any natural multiplier. The paper explains why this refutes the cited conjecture and extends the conclusion to real multipliers.

~~~sh
python -I -B verify.py audit
python -I -B verify.py integer
~~~

These commands inspect the proof inventory and repeat the finite counts. As a control, base 10 keeps the 49 two-digit inputs distinct but merges outputs and loses the advantage. The [reproduction guide](REPRODUCTION.md) describes rebuilding the proofs and replaying the export with Nanoda.

## Release and attribution

Run the quick checks from the repository root with Python 3.11 or later. To rebuild the paper, run `pdflatex -no-shell-escape -halt-on-error main.tex` twice in the paper directory. The [release](https://github.com/OneMoreCupOfCoffee/signed-sums/releases/tag/v1) includes the PDF, a single-file TeX archive, a standalone Lean supplement with proof exports, and SHA-256 digests. The [notices](notices/) identify upstream dependencies and their terms.

Nicholas Beauchamp directed the investigation of which relationships survive order-based representations and requested formal verification. OpenAI Codex identified the specific conjecture, searched for examples, developed the counterexample and its amplification, wrote the proofs and the Lean and Python code, reviewed the literature and drafted and revised the manuscript.

The text is primarily AI-generated. The contributor reported no portion of the mathematical contribution both checked and understood by a human at initial release. The formal checks apply to the stated Lean results. Independent specialist review and priority assessment remain open.
