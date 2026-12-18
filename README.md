# An unbounded gap for signed Littlewood–Offord sums

[**Nicholas Beauchamp**](https://orcid.org/0009-0003-4940-3863) · Research preprint · 18 December 2026 · [Version 2](https://github.com/OneMoreCupOfCoffee/signed-sums/releases/tag/v2)

[Read the paper](paper/signed-sums.pdf) · [TeX source](paper/main.tex) · [Lean supplement](https://github.com/OneMoreCupOfCoffee/signed-sums/releases/download/v2/signed-sums-lean-supplement.zip) · [Reproduction guide](REPRODUCTION.md)

## Can choosing the signs always give the most likely sum?

Choose three numbers $X,Y,Z$ independently and uniformly from the seven integers **0, 4, 8, 15, 16, 17, 30**, allowing repetitions. Before drawing them, choose a plus or minus sign for each number and a target. How often can the signed sum equal the target?

There are 343 equally likely ordered triples. No choice succeeds for more than 16 triples, and $X+Y-Z=0$ attains that number. Now give the last number twice the weight. The equation $X+Y-2Z=0$ holds for 17 triples. In each of those triples, $Z$ is the midpoint of $X$ and $Y$.

[Juškevičius and Kurauskas, Conjecture 1, page 18](https://arxiv.org/pdf/1912.08770v2#page=18) proposed that a suitable choice of signs could match or beat every choice of nonzero real coefficients. The same three draws appear on both sides of the comparison. The extra midpoint triple disproves the conjecture in one dimension.

## How one extra triple becomes an unbounded ratio

Write each number with two base-256 digits chosen independently from the same set. Every possible output digit lies between −90 and 90. Two distinct integers in that range differ by less than 256, so the sum determines its last output digit. Subtract that digit and divide by 256 to recover the next one.

The midpoint equation must hold at both positions. It therefore has $17^2=289$ solutions. The best signed sum has $16^2=256$. With $m$ digits, the probabilities are $(17/343)^m$ and $(16/343)^m$. Both tend to zero, while their ratio $(17/16)^m$ grows without bound. The number of draws stays fixed at three. The distribution changes with the digit count.

## Where to find the proof

| Question | Lean source |
| --- | --- |
| In what order are the signs, coefficients and target chosen? | [Review.question](odd/review/Question.lean) |
| Where is the counterexample proved? | [Review.certified](odd/review/Seal.lean) |
| How are the exact probabilities proved at each length? | [OddPower.mid, best and ceiling](odd/powers/Unbounded.lean) |
| What does the combined theorem say? | [Review.both](odd/powers/Joint.lean) proves the counterexample and separation for every natural multiplier. |

To exceed any fixed real multiplier, choose a natural number larger than it and apply the last result. Section 4 of the paper explains how the other conjecture, which uses reference distributions, differs.

## Repeat the counts

From the repository root, use Python 3.11 or later.

~~~sh
python -I -B verify.py audit
python -I -B verify.py integer
~~~

The first command checks the proof files against their recorded hashes. The second counts triples. Look for 17 versus 16 and 289 versus 256. The final test deliberately uses base 10, where different output words can have the same value. Its counts of 403 versus 483 show why the encoding matters.

The [reproduction guide](REPRODUCTION.md) describes how to rebuild the Lean proofs and run a second proof checker. The [release](https://github.com/OneMoreCupOfCoffee/signed-sums/releases/tag/v2) contains a PDF, the TeX source archive, the standalone Lean supplement and file hashes. To rebuild the PDF, run `pdflatex -no-shell-escape -halt-on-error main.tex` three times in the paper directory.

## Version history

The revision connects the midpoint example to the quantifiers in the conjecture and explains why the digit counts multiply. The mathematical results and Lean sources are unchanged.

[Version 1 on GitHub](https://github.com/OneMoreCupOfCoffee/signed-sums/releases/tag/v1) · [Version 1 on Hexagon](https://hexagonmath.org/abs/2612.03874v1)

## Corrections and attribution

Please [open an issue](https://github.com/OneMoreCupOfCoffee/signed-sums/issues) with the paper version and page or theorem number. For a reproduction problem, include the command, software versions and the first error. Remove personal paths and credentials before posting.

Nicholas Beauchamp directed the investigation and requested formal verification. OpenAI Codex identified the conjecture, searched for examples, developed the mathematical argument, wrote the Lean and Python code, checked the literature and drafted and revised the paper.

AI generated most of the text. For the original submission, Nicholas Beauchamp reported that no human had both checked and understood any part of the mathematical contribution. This preprint has not been peer reviewed.

The [notices](notices/) give the source revisions and terms for third-party materials. This release specifies no separate open-source license for the original code.
