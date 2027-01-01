# Erdős problem 588 in Lean

[Palomar entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000143) · [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/588.lean) · [Erdős problem 588](https://www.erdosproblems.com/588)

**Solved.** This is a complete Lean proof of [Erdős problem 588](https://www.erdosproblems.com/588).

Fix an integer $k\geq 4$. Among all sets of $n$ points in the real Euclidean plane with no $k+1$ collinear, let $f_k(n)$ be the maximum number of lines containing exactly $k$ of those points. Then
$$
f_k(n)=o(n^2)\quad(n\to\infty).
$$

* [Challenge.lean](Challenge.lean) states the problem for Comparator. It contains one deliberate statement placeholder and is independent of the solution.
* [Official.lean](Submission/E101/Official.lean) proves `Erdos588.erdos_588`. The [Euclidean definitions](Submission/E101/OfficialDefs.lean) and theorem signature are extracted from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/e028240a61822d970c933f4656f51da025cf200b/FormalConjectures/ErdosProblems/588.lean#L52-L69) at the pinned revision. Catalogue attributes and unrelated declarations are omitted.
* [From588.lean](Submission/E101/From588.lean) constructs the wire diagram directly from a finite subset of the Euclidean plane. Under the collinearity bound, every line with at least $k$ points contains exactly $k$.

## Argument

This proof extends [Epoch Research’s Lean proof of Erdős 101](https://github.com/epoch-research/LeanOpenProblems-results/tree/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-long-trajectory/b68p-seq-e101-0jjt5flxutgujf23/Erdos101.erdos_101/Submission). Most of the underlying Lean development, including the stationary limit, algebraic descent, incidence theory and finite polynomial certificates, comes from that work. [Nempnett Thrubwell’s preprint on collinear triples and visibility](https://hexagonmath.org/pdf/2612.01655v1) motivated the bounded-collinearity approach. Its cubic-curve theorem is never used as an assumption.

1. [Cap](Submission/E101/Cap.lean) selects a single counterexample parameter $K$ if the theorem fails. The same $K$ works for arbitrarily large configurations of positive quadratic density.
2. [From588](Submission/E101/From588.lean) applies a shear to give the points distinct first coordinates. Each point $(v,h)$ after this shear gives the wire $y=vt+h$. Every rich line gives a distinct intersection. We mark four wires there while retaining the upper bound $K$ on **all** concurrent wires.
3. [The sweep](Submission/E101/Sweep/Epoch.lean) weights a crossing of $m$ wires by $m$. Over all shifts it crosses a band boundary at most $m-1$ times. The cost $m(m-1)$ counts ordered pairs, and each pair occurs at just one crossing. This controls boundary losses even when $K$ is large. Later rank estimates may depend on $K$.
4. [The diagram exclusion](Submission/E101/Solution.lean) derives algebraic periods and a projective chart. Its two geometric cases would each produce dense additive tables. [The final obstruction](Submission/E101/Additive/Packet.lean) avoids at most $3K$ choices of the last step for each start and earlier step. This forces the required point off a specified line in the actual redrawing. The construction keeps the original four marked positions and uses the same finite polynomial identities.

## Proof size

The proof at [623ca5c](https://github.com/tokengr1nder/Erdos588/tree/623ca5cab75fefbf40e201b215da1f393067bebc) spans **38,891 lines in 90 Lean modules**, down from 63,904 lines in 538 modules at [the original release](https://github.com/tokengr1nder/Erdos588/tree/aebd8ab627eee5789942ed4939baf9f8d441126b). This saves 25,013 lines (39.1%). Counting only lines containing Lean code, the total fell from 47,027 to 29,961. These counts cover the full import closure of the theorem within this repository, including the certificate generator and data. They exclude Mathlib and the independent challenge.

The shorter proof shares [one growth estimate](Submission/E101/Geometry/RankLocal.lean) across four orientations and [one submodule argument](Submission/E101/Analysis/FitLaw.lean) across constant and polynomial readings. A [common approximation lemma](Submission/E101/Stationary/Stable.lean) handles both fixed and varying marginals. The theorem signature and Euclidean definitions are unchanged.

## Checking the proof

The repository pins Lean 4.35.0-rc2 and its matching Mathlib. With the pinned dependencies available, run the following in a clean checkout.

```sh
lake exe cache get
lake build Submission.E101.Official
lake env leanchecker --fresh --verbose Submission.E101.Official
```

To inspect the axiom report, place these two lines in a separate file `Audit.lean` and run `lake env lean Audit.lean`.

```lean
import Submission.E101.Official
#print axioms Erdos588.erdos_588
```

The expected list consists of `propext`, `Classical.choice` and `Quot.sound`. The separate statement-only module may be built with `lake build Challenge`. Comparator is configured in [comparator.json](comparator.json).

## Attribution and process

AI agents found the generalization and produced and checked the Lean proof under human direction. OpenAI Codex agents adapted the upstream proof, verified the statement and prepared the repository. Earlier exploratory work also involved Gemini. See [formalization.yaml](formalization.yaml) for scope, sources and review information.

* **Epoch Research / Epoch AI.** The upstream [FrontierMath Erdős results](https://github.com/epoch-research/LeanOpenProblems-results/tree/bc034f995df7176a1a44199f665f936b18ea0d17) are from the benchmark by Tom Adamczewski and Thomas F. Bloom. We adapt the long-trajectory GPT-6.2 Astra proof for problem 101, [submission tree](https://github.com/epoch-research/LeanOpenProblems-results/tree/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-long-trajectory/b68p-seq-e101-0jjt5flxutgujf23/Erdos101.erdos_101/Submission), Git tree `a64b40cc3888ecefac4bb0092507d6759198c9be`. The changes include the input, sweep weights, rank and sampling estimates, decomposition of exact certificate checks, imports and module visibility. See [Epoch’s attribution terms](https://epoch.ai/latest/announcing-frontiermath-erdos) and [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
* **The Formal Conjectures Authors.** The [geometric definitions](https://github.com/google-deepmind/formal-conjectures/blob/e028240a61822d970c933f4656f51da025cf200b/FormalConjecturesForMathlib/Geometry/2d.lean) and [problem statement](https://github.com/google-deepmind/formal-conjectures/blob/e028240a61822d970c933f4656f51da025cf200b/FormalConjectures/ErdosProblems/588.lean) are copyright 2025 and 2026 respectively and licensed under Apache 2.0. The declarations were extracted into self-contained modules with narrower imports and the solution supplies the proof.

This project is licensed under the [GNU General Public License, version 3](LICENSE), with the Formal Conjectures statement and geometric definitions under the [Apache License 2.0](LICENSES/Apache-2.0.txt) and material from Epoch Research’s Erdős 101 proof under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). No endorsement by any upstream author is implied.
