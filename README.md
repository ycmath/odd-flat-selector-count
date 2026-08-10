# Exact Selector Counting on the Odd Flat Carrier

**Won Chul Yang** — public edition v1.0 (2026)

DOI: [10.5281/zenodo.21868044](https://doi.org/10.5281/zenodo.21868044)

Part of the [Dual-Rail Carrier Program](https://github.com/ycmath/dual-rail-carrier-program) &mdash; the series hub (map, citation DAG, DOIs, release standards).

Two results about the clone G = Clo{∧, ∨, P} on the odd flat carrier —
the height-two lattice with k rail-swap atom pairs plus one swap-fixed
atom e:

1. **The linear routing law is false for n ≥ 3.** The explicit term
   `Q₂ = (x₁ ∧ (x₂ ∨ Px₂)) ∨ (x₂ ∧ Px₂)` routes conditionally on a
   coordinate — to e when x₂ = e, to x₁ otherwise — which no global
   routing target (2n + 1 of them) produces.
2. **The exact ternary selector count** over the base x₁, for every
   k ≥ 3:

   > **C(3, k≥3) = 45³ + 6·45² = 103,275.**

   Realizable selector tables = tables satisfying three necessity laws
   (signed binary minors; the constant-e slice sparsity law
   #{i : A_i ≠ e} ≤ 1; the BX-forcing law A_i ≠ e ⟹ B_{i,X} = e),
   with sufficiency by Baker–Pixley near-unanimity interpolation over
   certified pair witnesses. Envelope chain:
   2,460,375 → 166,375 → 151,875 → **103,275**.

The paper is a certified-computation argument: the structural spine
(cell reduction, the refutation, the interpolation lemma, the counting)
is proved in full and machine-verified in Lean 4; the four finite
closure facts it consumes are shipped as replayable certificates,
independently reproduced for this edition.

## Contents

```
paper/            the paper (md + LaTeX + PDF)
lean/flatcarrier/ the Lean 4 development (core only; no mathlib):
    MajorityLift.lean  the abstract Baker–Pixley-style interpolation
                       lemma (constructive finite choice; no classical
                       choice)
    M9.lean            the concrete 9-element odd flat carrier (k = 3):
                       lattice sanity, the NU₃ near-unanimity law, the
                       Q₂ refutation behavior and non-globality, and
                       the count arithmetic — all kernel decide
    axcheck.log        per-theorem #print axioms of a clean build
verification/     the certified layer:
    verify_final_counts_and_witness.py   arithmetic + witnesses (PASS)
    step8_projection_saturation_replay.cpp  the pair-witness saturation
    step8_majority_lift_transport_kernel.py the finite-premise kernel
    certificates/                        frozen outputs, incl. an
                                         independent local rebuild of
                                         the C++ replay (byte-identical)
```

Historical tag strings (internal program codenames) appear inside the
certificate outputs; they are kept verbatim because the certificates are
hash- and byte-bound to the shipped outputs.

## Verification status

- **Lean**: core Lean 4 only (toolchain pinned), no `native_decide`, no
  `sorry`, no `axiom` declarations, no classical choice in the
  interpolation lemma. Kernel axiom profile at most
  `[propext, Quot.sound]`; the count arithmetic is axiom-free. See
  `lean/flatcarrier/axcheck.log`.
- **Certificates**: the arithmetic/witness script re-run PASS; the C++
  saturation replay recompiled from source on an independent toolchain
  with byte-identical output (shipped alongside the original).

To rebuild the Lean layer:

```
cd lean/flatcarrier
lake build
```

## Scope

The count is asserted for k ≥ 3; k = 2 is not claimed. The result is a
selector count (a size statement about extension data), not an
obstruction-theoretic invariant. The general-arity count, the
equal-fiber factorization, and the general fixed-point-free product
formula are stated as open problems in the paper.

## Companion releases

- *The Resolved-Face Crown of the Dual-Rail Carrier*:
  https://github.com/ycmath/dual-rail-crown
  (DOI: 10.5281/zenodo.21866741) — proves the k = 1 crown constituent
  of the fixed-point-free factor.
- *The Price of NOT on D4*:
  https://github.com/ycmath/price-of-not-on-d4
  (DOI: 10.5281/zenodo.21800033).
- *T₀ Is a Maximal Clone on the Three-Element Domain*:
  https://github.com/ycmath/t0-coatom-ternary
  (DOI: 10.5281/zenodo.21866478).
- *Finite-Energy Epistemic Logic with Conservative Pointed Extension
  and Negation Geometry*:
  https://github.com/ycmath/finite-energy-epistemic-logic
  (DOI: 10.5281/zenodo.21800031).

## Authorship & provenance

Won Chul Yang, independent researcher. The mathematics is the author's,
developed inside the author's flat-carrier programme; the finite closure
computations were produced and certified inside that programme and
independently reproduced for this edition. AI assistance (Anthropic
Claude family) was used for the machine-verification layer — the Lean 4
development, the certificate replays, and manuscript preparation — with
the Lean 4 kernel as the acceptance gate for that layer. Corrections
are invited.

## License

- Lean artifacts, scripts, and certificates: Apache-2.0 (`LICENSE`)
- Text (paper, README): CC BY 4.0 (`LICENSE-text`)
