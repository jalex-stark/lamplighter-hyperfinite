# Borel actions of the lamplighter group are hyperfinite

The paper proof is in `docs/proof.md`. This Lean 4 project formalizes its reduction.

## Main theorem

The theorem `Lamplighter.lamplighter_hyperfinite` is in `Lamplighter/Final.lean`. It says:

> Let a Borel action of ℤ₂ ≀ ℤ on a standard Borel space be given, encoded as `LAction X 1`. Assume `JKL_Statement`, `IntervalExhaustion_Statement` and `CJMST_Statement`. Then the orbit equivalence relation is hyperfinite.

`#print axioms Lamplighter.lamplighter_hyperfinite` reports only `propext`, `Classical.choice` and `Quot.sound`. The project contains no `sorry` and no `axiom`.

Spaces are taken in `Type` (universe 0). Every standard Borel space is isomorphic to one there, so this loses nothing.

## The three hypotheses

These are published theorems, stated as `Prop`s and passed in as hypotheses.

| Hypothesis | File | What it is |
|---|---|---|
| `JKL_Statement` | `Framework.lean` | Jackson–Kechris–Louveau (2002), Prop. 1.3(vii): a CBER that contains a hyperfinite CBER with finite index is hyperfinite. |
| `IntervalExhaustion_Statement` | `Framework.lean` | Aperiodic Borel ℤ-actions admit interval exhaustions. Due to Weiss and Slaman–Steel, via the markers of Kechris–Miller (Lemma 6.7). |
| `CJMST_Statement` | `Induce.lean` | Free Borel actions of ℤ₂ ≀ ℤ are hyperfinite: Conley–Jackson–Marks–Seward–Tucker-Drob (arXiv:2009.06721). |

## What is machine-checked

| File | Content |
|---|---|
| `Main.lean` | Step 0, the cover by stabilizer type; the Step-3 reduction from Γ to Γ_k; the gluing (`main`, which takes the periodic case as a hypothesis). |
| `Step1.lean` | Step 1: some stabilizer element moves the lamplighter, so JKL applies. |
| `Intervals.lean`, `Step2.lean` | Step 2: a free ℤ-factor is present. This is the new argument. |
| `Decomp.lean` | The algebra of Step 3. If `I` is a maximal residue set with `B ∩ A_I = 0`, then `A = W + A_I + B` with `W` finite. The proof is elementary, with no module structure theory. |
| `Remap.lean` | `A_I ⋊ ⟨t^k⟩ ≅ A ⋊ ⟨t^r⟩` with `r = |I|`, via `mapDomain`. |
| `Induce.lean` | Free actions of `A ⋊ ⟨t^r⟩` are hyperfinite: CJMST applied to the induced action on `Z × Fin r`. |
| `Transfer.lean` | Pullback along injections, subtypes, restricted actions, and aperiodic ℤ-actions. |
| `Periodic.lean` | Step 3 itself (`periodicCase`): `PeriodicCase_Statement` from JKL, interval exhaustion and CJMST. |
| `Final.lean` | `lamplighter_hyperfinite`. |

## Building

Install Lean via [elan](https://github.com/leanprover/elan). Then run:

```
lake exe cache get   # download prebuilt Mathlib
lake build
```

To check the axioms, run `#print axioms Lamplighter.lamplighter_hyperfinite` in a file that imports `Lamplighter`.
