# The Amadio–Curien problem and the third stable endomorphism space

**Yuxu Chen** · Lean 4.35.0 · Mathlib v4.35.0 · [Apache-2.0](LICENSE)

Which ω-algebraic meet-cpos can occur together in a cartesian closed full
subcategory with stable maps? The greatest such class consists of the
countably based stable bifinites. Membership can be tested on a single
function space, the third iterated stable endomorphism space. The example
in Theorem 1.3 rules out a single iteration. Whether two suffice remains
open in this work.

[Statements](Challenge.lean) · [Main proofs](Solution.lean) · [Foundations](Solution/Foundation.lean) · [Comparison targets](comparator.json) · [Sources and disclosures](formalization.yaml)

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

| Manuscript | Lean declaration | Claim |
| --- | --- | --- |
| 1.1 | `third_iff` | For every pointed meet-cpo $D$, $D_3$ is ω-algebraic if and only if $D$ belongs to `SB`. The iteration uses compatible-meet preservation. |
| 1.2 | `amadio_curien` | For either arrow convention, `SB` itself has a terminal object, binary products and exponentials and contains every full subcategory of ω-algebraic meet-cpos with those properties. |
| 1.2 | `amadio_curien_mathlib` | The same greatest-class assertion using Mathlib's cartesian monoidal structures with right adjoints to tensoring. The choice of cartesian structure is unrestricted. |
| 1.3 | `OneStep.one_step` | The countable bounded-complete ladder below separates ω-algebraicity of the first space from stable bifiniteness under both conventions. |

The ladder of Section 11 has a bottom element, points indexed by natural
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

## What to check

The problem appears in Amadio and Curien, [*Domains and Lambda-Calculi*,
Chapter 12](https://doi.org/10.1017/CBO9780511983504.014), §12.4, after
Exercise 12.4.11. Earlier work by [Xi, Yang and Kou](https://doi.org/10.1016/j.ic.2018.04.003)
studied the case with the diamond lattice present. Here the containment
argument applies to every candidate class, including classes omitting that
lattice. In Section 10, `FullCCC.contained` applies `Realized.next` three
times to recover the successive endomorphism spaces up to order isomorphism.

For Theorem 1.1, `three_iterates` starts from the ω-algebraicity of $D_3$.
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

The source is Yuxu Chen’s unpublished manuscript *The Amadio–Curien
problem* (snapshot of 12 December 2026, Theorems 1.1–1.3).
The author’s accompanying Lean 4.30.0-rc2 development is ported here
to Lean 4.35.0. The proof file was split at the start of the arguments
on inheritance and retractions. The metadata identifies the private
manuscript and original Lean file by SHA-256. The scope is the three
main results. Novelty and priority have not been independently established.

The author reports using ChatGPT Astra6.3 for the original Lean proofs.
OpenAI Codex assisted with the port, interface checks and packaging.
Independent human mathematical review is pending.
