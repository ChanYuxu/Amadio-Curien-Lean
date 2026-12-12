# The Amadio–Curien problem and the third stable endomorphism space

**Yuxu Chen** · Lean 4.35.0 · Mathlib v4.35.0 · [Apache-2.0](LICENSE)

## The Amadio–Curien problem

In 1991, [Roberto Amadio](https://doi.org/10.1007/BFb0013454) asked whether the
countably based stable bifinites form the **largest cartesian closed full
subcategory** of the ω-algebraic meet-cpos with stable maps. Amadio and
Pierre-Louis Curien posed the question again in [*Domains and Lambda-Calculi*](https://doi.org/10.1017/CBO9780511983504.014)
(1998, §12.4, after Exercise 12.4.11). Write `SB` for the countably based stable bifinites.

**This Lean 4 development proves that the answer is yes.** For both
conventions on stable maps, every such subcategory is contained in `SB`.
The proof gives a test for membership using just the third iterated
endomorphism space of a single domain.

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Foundations](Solution/Foundation.lean) · [Comparison targets](comparator.json) · [Sources and disclosures](formalization.yaml)

### From maximality to the largest subcategory

[Zhang and Jiang (2005)](https://doi.org/10.1016/j.ic.2005.06.001) proved a
necessary finiteness condition. In every domain in such a subcategory, each
compact element has only finitely many elements below it.
[Xi, He and Yang (2017)](https://doi.org/10.1016/j.tcs.2017.01.024) and
[Xi, Yang and Kou (2018)](https://doi.org/10.1016/j.ic.2018.04.003) established
the maximality of `SB`. They used particular finite domains as tests, including
the five-element diamond lattice in the 2018 result.

Maximality rules out a proper extension of `SB`. Could a cartesian closed
full subcategory omit the test domain and contain an object outside `SB`?
The proof here constructs the finite test it needs from that object itself.
This gives the containment for every candidate subcategory.

## Conventions

Directed sets are nonempty. A meet-cpo is a pointed dcpo with meets of
pairs having a common upper bound. Meeting with a fixed element preserves
a directed supremum whenever that element is compatible with the supremum.
An ω-algebraic poset is algebraic with countably many compact elements.

Write $D_0=D$ and $D_{i+1}=[D_i\to D_i]$. The arrows are Scott-continuous
maps preserving compatible binary meets. The order is Berry's stable order,
so $f\leq_s g$ means pointwise comparison together with
$f(x)=f(y)\wedge g(x)$ for $x\leq y$. Maps need not preserve bottom.
A meet-cpo is stably bifinite if all finite-image endomaps below the
identity form a directed set with supremum the identity in this order.
The class `SB` also requires ω-algebraicity.

Under the least-input convention, whenever $b\leq f(x)$, the set of
$t\leq x$ with $b\leq f(t)$ has a least element. Requests range over all
elements. The lemma `LeastInputs.stable` justifies representing such maps
as a subtype of the maps preserving compatible meets.

## Results

All names below are in `StableBifiniteness`. The carrier universe is arbitrary.

| Lean declaration | Claim |
| --- | --- |
| [`third_iff`](Challenge.lean#L136) | For every pointed meet-cpo $D$, $D_3$ is ω-algebraic if and only if $D$ belongs to `SB`. The iteration uses compatible-meet preservation. |
| [`amadio_curien`](Challenge.lean#L208) | For either arrow convention, `SB` has a terminal object, binary products and exponentials and contains every full subcategory of ω-algebraic meet-cpos with those properties. |
| [`amadio_curien_mathlib`](Challenge.lean#L235) | The same assertion in Mathlib, allowing any cartesian monoidal structure with right adjoints to tensoring. |
| [`OneStep.one_step`](Challenge.lean#L290) | A countable bounded-complete meet-cpo of height two has an ω-algebraic first space under both conventions and fails stable bifiniteness. |

### Why one iteration is insufficient

The ladder `OneStep.Ladder` has a bottom element, points indexed by natural
numbers and lines. Line $n$ lies above the points numbered $n\bmod 2$, $n+2$ and
$n+3$. The longest chains have two strict steps. Every element is compact
and has a finite principal ideal. Some finite set of compacts has infinite
closure under downward closure and minimal upper bounds of finite subsets,
including the empty subset. The ladder fails stable bifiniteness.

Every first-level endomap of the ladder has least inputs.
`OneStep.firstIso` identifies the two first spaces, which are ω-algebraic.
On this common first space, the proof embeds the power set of the naturals
into the compact elements of each second space, `End (End Ladder)` and
`MinimumEnd (End Ladder)`. This gives a lower bound of continuum in each case.
Whether two iterations suffice for the characterization remains open here.

## What to check

For an object $D$ of a candidate subcategory, [`FullCCC.contained`](Solution.lean#L1629)
applies `Realized.next` three times. This recovers each successive endomorphism
space up to order isomorphism inside the subcategory. In particular, $D_3$
is ω-algebraic.

The proof of [`three_iterates`](Solution.lean#L1551) starts from this last fact.
Repeated use of `omega_down` gives the corresponding property at the lower
levels. To show that the closure of any finite set of compact elements
is finite, the proof splits according to whether $D$ has a finite
cofinal subset. Each branch assumes an infinite closure for a contradiction.

* Without a finite cofinal subset, `third_no_finite_cofinal` obtains
  arbitrarily large families of pairwise incompatible elements. These
  allow the proof to encode a finite lattice of sections. The finite
  test from `Circuit.intrinsic_test` then applies via `counting_transfer`.
* With a finite cofinal subset, `third_finite_cofinal` uses
  `terminal_stage` to select a cone. There a binary implication forces
  an atom. The proof derives the necessary step functions directly in
  `Gate.all_steps` and applies `count_forced`.

In either case the compact elements of $D_3$ would encode all subsets
of the natural numbers, contradicting countability. The resulting finite
closure property yields stable bifiniteness via `bifinite_of_closed`.
Conversely, `third_of_sb` applies `SB.arrow` three times.

## Comparison interface

The Challenge and Solution modules expose matching declaration names.
`Solution.lean` imports `Solution/Foundation.lean`, which contains the
order theory, stable function spaces and finite tests.
The four theorems and two structure values left open in the challenge are
all supplied in the solution. The carriers and partial orders are fixed
in the challenge. The structure laws uniquely determine bottom and every
compatible meet. The arbitrary values of a total meet on incompatible
pairs are immaterial because the laws and map conditions require a common
upper bound. `Hom.space` constructs the function-space structure with
pointwise directed suprema and compatible meets. `OneStep.meetCpo` supplies
the structure on the incidence order, where directed sets attain their
suprema. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

With Git and Lean via elan, run the following in the directory containing `lakefile.toml`.

```sh
lake exe cache get Mathlib.CategoryTheory.Monoidal.Closed.Cartesian \
  Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Powerset Mathlib.Data.Fintype.Prod \
  Mathlib.Data.Fintype.Sigma Mathlib.Data.Fintype.Sum Mathlib.Data.Set.Countable \
  Mathlib.Data.Set.Finite.Lattice Mathlib.Order.Interval.Finset.Nat
lake build
lake env leanchecker --fresh Solution.Foundation
lake env leanchecker --fresh Solution
```

The six `sorry` warnings in `Challenge.lean` mark the comparison targets.
On Linux with bubblewrap available, run `lake comparator` to compare the
declarations. The registry performs its own verification and automated review.

## Provenance

Yuxu Chen presents these results in Lean 4. The statements and definitions
are in [Challenge.lean](Challenge.lean). The proofs are in
[Solution.lean](Solution.lean) and [Solution/Foundation.lean](Solution/Foundation.lean).
The references above give the historical background. The project makes no
claim of priority.

This repository ports the author's earlier single-file Lean development
from Lean 4.30.0-rc2 to Lean 4.35.0. The original Lean file is identified
by its SHA-256 in [formalization.yaml](formalization.yaml). The author
reports using ChatGPT Astra6.3 for the original Lean proofs. OpenAI Codex
assisted with the port, comparison interface, checks and documentation.
Independent human mathematical review is pending.
