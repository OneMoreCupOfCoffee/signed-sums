# An unbounded gap for signed Littlewood–Offord sums

Version 2 · 18 December 2026

## What the proof checks

Read [Review.question](odd/review/Question.lean) alongside [Conjecture 1 in §5, page 18](https://arxiv.org/pdf/1912.08770v2#page=18). The Lean statement specializes the conjecture to three independent, identically distributed integer variables. The sign choice precedes the arbitrary nonzero real coefficients and real target. Both sides use the same variables. The supremum on the right equals a maximum for the finite laws here.

* [Review.certified](odd/review/Seal.lean) refutes this special case using the uniform law on {0, 4, 8, 15, 16, 17, 30}.
* [OddPower.mid, best and ceiling](odd/powers/Unbounded.lean) prove for each digit count m that the midpoint probability is (17/343)ᵐ and the largest signed point mass is (16/343)ᵐ. The latter is attained by X + Y − Z at zero. [Encode.lean](odd/powers/Encode.lean) handles the base-256 encoding, including uniqueness of output digits.
* [Review.both](odd/powers/Joint.lean) combines the refutation with [Amplification.separation](odd/powers/Amplification.lean). For any natural multiplier C, the construction uses m = 16C + 1 digits. The extension to any finite real multiplier follows on paper by choosing a larger natural number. The distribution changes with m.

In the paper, $q(W)$ denotes the largest point mass of a random vector. In [Law.lean](odd/powers/Law.lean), `OddPower.q` assigns the uniform weight to an individual word. The code expresses the largest signed atom as a supremum over integer targets.

## Quick checks

Use Python 3.11 or later from the directory containing this file. These commands require only the standard library.

~~~sh
python -I -B verify.py audit
python -I -B verify.py integer
~~~

The first command checks the [SHA-256 list](PROOF-SHA256SUMS) for the proof sources, numerical data, tools and notices. The second runs both counting scripts. [ie_recount.py](odd/ie_recount.py) checks the pair-sum argument, enumerates all 343 ordered triples for each of nine forms, calculates the same counts by convolution and compares every [histogram](odd/ie_evidence.json). The midpoint gives 17 triples at zero. The best sign choice gives 16.

[recount.py](odd/powers/recount.py) checks 117,649 ordered triples for each form on 49 two-digit inputs. At base 256 the two counts become 289 and 256, respectively. A control at base 10 still has 49 distinct inputs but merges distinct outputs. The counts become 403 and 483. This illustrates why the proof requires uniqueness for output digits.

The separate proof supplement attached to the release includes an `evidence/` directory. From its extracted root, check the records against the included sources.

~~~sh
python -I -B verify.py audit --evidence evidence
~~~

This checks file digests and consistency of the recorded results. A digest list detects changes relative to that list. Compare the archive digest with a separately obtained value to authenticate the copy. To run the mathematical checks again, continue below.

## Replay the exported proof without Lean

Build [Nanoda at the recorded commit](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) with `cargo build --release --bin nanoda_bin`. Use the full path to the resulting executable in place of `PATH_TO_NANODA`. From the extracted supplement, run

~~~sh
python -I -B odd/review/portable.py PATH_TO_NANODA evidence/export
~~~

The SHA-256 of `evidence/export/proof.ndjson` is `9cd4469217e6fe66aa5ca49da56074972ac49939be427dd4d8a848b9d2432cd9`. Nanoda should report `Checked 22057 declarations with no errors` and print the statements to a temporary file. The script compares this output with `evidence/export/readback.txt`. It then replaces the final theorem's proof with its type in a temporary copy. The expected rejection of this copy tests the checker. The export remains unchanged.

Read `evidence/export/readback.txt` to compare the mathematical statements with the article. The permitted axioms are propositional extensionality, classical choice and quotient soundness. This replay checks the exported declarations. To verify the connection with source files and imports, rebuild and export from trusted dependencies.

## Rebuild from the Lean sources

Use a fresh project output directory, Lean 4.34.0 and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/5ed2965256430c3649e86755f9576b54eca72435). Start in the directory containing `verify.py`. With Git, elan and Lake installed, use a new sibling directory for the dependencies.

~~~sh
elan toolchain install leanprover/lean4:v4.34.0
git clone https://github.com/leanprover-community/mathlib4.git ../signed-mathlib
cd ../signed-mathlib
git checkout --detach 5ed2965256430c3649e86755f9576b54eca72435
lake exe cache get
~~~

If the cache is incomplete, build the missing dependencies with Lake. The [revision list](notices/sources.json) gives the upstream sources. The scripts use the prefix `CUBE_` for historical reasons. In a POSIX shell, if you followed the commands above, use the following lines.

~~~sh
cd -
export CUBE_LEAN="$(elan which lean)"
export CUBE_MATHLIB="$(cd ../signed-mathlib && pwd)"
~~~

In PowerShell, save your starting directory with `$project = (Get-Location).Path` before cloning Mathlib. From the Mathlib checkout after the cache step, run

~~~powershell
$env:CUBE_LEAN = (elan which lean).Trim()
$env:CUBE_MATHLIB = (Get-Location).Path
Set-Location -LiteralPath $project
~~~

The path variables have the following meanings.

| Variable | Value |
| --- | --- |
| `CUBE_LEAN` | Lean 4.34.0 executable, obtainable with `elan which lean` |
| `CUBE_MATHLIB` | Root of the built Mathlib checkout, including its `.lake` directory |
| `CUBE_CHECKER` | Optional path to the matching `leanchecker`, which defaults to the same directory as Lean |

~~~sh
python -B odd/powers/check.py ../signed-objects
~~~

[check.py](odd/powers/check.py) compiles 14 project modules, treats warnings as errors, checks 61 axiom reports, then runs `leanchecker` on all 14 modules. It generates `checked.json` in the new output directory. The source hashes, theorem names and axioms should match `evidence/checked.json`. Timestamps, local executable hashes and compiled object hashes can vary.

## Regenerate the export

Set `CUBE_TOOLCHAIN` to the absolute path of a directory containing the two checkouts below. Keep the Lean and Mathlib variables set. The [tool record](odd/review/tools.json) lists source revisions and the hashes of the local Windows binaries.

| Checkout below `CUBE_TOOLCHAIN` | Build in that directory |
| --- | --- |
| [exporter](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) at `076e8e5` | `lake build lean4export` |
| [nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) at `7aa17cf` | `cargo build --release --bin nanoda_bin` |

Use the object directory from the previous step and another unused directory for the new export. Run this command from the supplement root.

~~~sh
python -B odd/powers/export.py ../signed-objects ../signed-export
~~~

[export.py](odd/powers/export.py) verifies the build receipt, exports `Review.both` and its dependencies, runs Nanoda and repeats the damaged-proof control. Compare the new proof digest and statement readback with the supplied records. Investigate differences in versions, source hashes, axiom use or theorem statements before relying on a changed export.

## Scope and credits

These are local computational checks. Interpretation of the cited conjecture, independent reproduction, priority and specialist assessment remain separate questions. Nicholas Beauchamp directed the investigation and requested formal verification. OpenAI Codex developed the construction, proof, software and exposition with that direction. The article describes the contributions in more detail.

The export includes declarations from Lean, Mathlib and their dependencies. The [notices directory](notices/) includes the corresponding third-party license texts and source revisions.
