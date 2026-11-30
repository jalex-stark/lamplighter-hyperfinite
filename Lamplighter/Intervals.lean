import Lamplighter.Framework

/-!
# Interval coordinates

From an interval exhaustion `F` of an aperiodic `φ` on `P`, extract for each `y ∈ P`:
* `off n y`: how far the `F n`-class of `y` extends backwards,
* `fwd n y`: how far it extends forwards.

So the class is `{φ^i y : -off ≤ i ≤ fwd}`.
-/

open MeasureTheory

namespace Lamplighter

set_option linter.unusedSectionVars false

lemma measurable_perm_zpow {Y : Type*} [MeasurableSpace Y] (φ : Equiv.Perm Y)
    (h1 : Measurable φ) (h2 : Measurable φ.symm) (m : ℤ) : Measurable (φ ^ m : Equiv.Perm Y) := by
  induction m using Int.induction_on with
  | zero => simpa using measurable_id
  | succ n ih => rw [zpow_add_one]; exact ih.comp h1
  | pred n ih => rw [zpow_sub_one]; exact ih.comp h2

lemma perm_zpow_add_apply {Y : Type*} (φ : Equiv.Perm Y) (i j : ℤ) (y : Y) :
    (φ ^ (i + j)) y = (φ ^ i) ((φ ^ j) y) := by
  rw [zpow_add, Equiv.Perm.mul_apply]

namespace Intervals

variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]

/-- The output of `IntervalExhaustion_Statement`, packaged with its hypotheses. -/
structure Data (φ : Equiv.Perm Y) (F : ℕ → Y → Y → Prop) (P : Set Y) : Prop where
  φmeas : Measurable φ
  φsymm : Measurable φ.symm
  Pmeas : MeasurableSet P
  Pinv : ∀ y, y ∈ P ↔ φ y ∈ P
  aper : ∀ y ∈ P, ∀ m : ℤ, m ≠ 0 → (φ ^ m) y ≠ y
  fber : ∀ n, IsFBER (F n)
  mono : ∀ n y y', F n y y' → F (n + 1) y y'
  orbit : ∀ n y y', F n y y' → ∃ m : ℤ, y' = (φ ^ m) y
  convex : ∀ n, ∀ y ∈ P, ∀ j : ℕ, F n y ((φ ^ (j : ℤ)) y) → ∀ i ≤ j, F n y ((φ ^ (i : ℤ)) y)
  exhaust : ∀ y ∈ P, ∀ m : ℤ, ∃ n, F n y ((φ ^ m) y)

variable {φ : Equiv.Perm Y} {F : ℕ → Y → Y → Prop} {P : Set Y} (D : Data φ F P)

include D

lemma Data.zpow_mem (m : ℤ) : ∀ {y}, y ∈ P → (φ ^ m) y ∈ P := by
  induction m using Int.induction_on with
  | zero => intro y hy; simpa using hy
  | succ n ih =>
    intro y hy; rw [zpow_add_one, Equiv.Perm.mul_apply]; exact ih ((D.Pinv y).1 hy)
  | pred n ih =>
    intro y hy; rw [zpow_sub_one, Equiv.Perm.mul_apply]; apply ih
    rw [D.Pinv]; simpa using hy

lemma Data.zpow_inj {y : Y} (hy : y ∈ P) {i j : ℤ} (h : (φ ^ i) y = (φ ^ j) y) : i = j := by
  by_contra hne
  apply D.aper y hy (-j + i) (by omega)
  rw [perm_zpow_add_apply, h, ← perm_zpow_add_apply]; simp

lemma Data.refl (n : ℕ) (y : Y) : F n y y := (D.fber n).equiv.refl y
lemma Data.symm {n : ℕ} {y y' : Y} (h : F n y y') : F n y' y := (D.fber n).equiv.symm h
lemma Data.trans {n : ℕ} {y y' y'' : Y} (h : F n y y') (h' : F n y' y'') : F n y y'' :=
  (D.fber n).equiv.trans h h'

lemma Data.mono_le {n n' : ℕ} (hn : n ≤ n') {y y' : Y} (h : F n y y') : F n' y y' := by
  induction hn with
  | refl => exact h
  | step _ ih => exact D.mono _ _ _ ih

/-- Backward convexity. -/
lemma Data.convex_back (n : ℕ) {y : Y} (hy : y ∈ P) (j : ℕ) (h : F n y ((φ ^ (-(j : ℤ))) y))
    (i : ℕ) (hij : i ≤ j) : F n y ((φ ^ (-(i : ℤ))) y) := by
  set z := (φ ^ (-(j : ℤ))) y with hz
  have hzP : z ∈ P := D.zpow_mem _ hy
  have hzy : y = (φ ^ (j : ℤ)) z := by rw [hz, ← perm_zpow_add_apply]; simp
  have h1 : F n z ((φ ^ (j : ℤ)) z) := by rw [← hzy]; exact D.symm h
  have h2 := D.convex n z hzP j h1 (j - i) (by omega)
  have h3 : (φ ^ (((j - i : ℕ) : ℤ))) z = (φ ^ (-(i : ℤ))) y := by
    rw [hz, ← perm_zpow_add_apply]; congr 2; push_cast [Nat.cast_sub hij]; ring
  rw [h3] at h2
  exact D.trans h h2

lemma Data.finite_fwd (n : ℕ) {y : Y} (hy : y ∈ P) :
    {j : ℕ | F n y ((φ ^ (j : ℤ)) y)}.Finite := by
  apply ((D.fber n).fin y).preimage
  intro i _ j _ hij
  have := D.zpow_inj hy hij
  omega

lemma Data.finite_back (n : ℕ) {y : Y} (hy : y ∈ P) :
    {j : ℕ | F n y ((φ ^ (-(j : ℤ))) y)}.Finite := by
  apply ((D.fber n).fin y).preimage
  intro i _ j _ hij
  have := D.zpow_inj hy hij
  omega

omit D in
/-- Forward extent of the `F n`-class of `y`. -/
noncomputable def fwd (F : ℕ → Y → Y → Prop) (φ : Equiv.Perm Y) (n : ℕ) (y : Y) : ℕ :=
  sSup {j : ℕ | F n y ((φ ^ (j : ℤ)) y)}

omit D in
/-- Backward extent of the `F n`-class of `y`. -/
noncomputable def off (F : ℕ → Y → Y → Prop) (φ : Equiv.Perm Y) (n : ℕ) (y : Y) : ℕ :=
  sSup {j : ℕ | F n y ((φ ^ (-(j : ℤ))) y)}

lemma Data.fwd_spec (n : ℕ) {y : Y} (hy : y ∈ P) (j : ℕ) :
    F n y ((φ ^ (j : ℤ)) y) ↔ j ≤ fwd F φ n y := by
  have hbdd := (D.finite_fwd n hy).bddAbove
  have hne : ({j : ℕ | F n y ((φ ^ (j : ℤ)) y)}).Nonempty := ⟨0, by simpa using D.refl n y⟩
  constructor
  · intro h; exact le_csSup hbdd h
  · intro h
    exact D.convex n y hy _ (Nat.sSup_mem hne hbdd) j h

lemma Data.off_spec (n : ℕ) {y : Y} (hy : y ∈ P) (j : ℕ) :
    F n y ((φ ^ (-(j : ℤ))) y) ↔ j ≤ off F φ n y := by
  have hbdd := (D.finite_back n hy).bddAbove
  have hne : ({j : ℕ | F n y ((φ ^ (-(j : ℤ))) y)}).Nonempty := ⟨0, by simpa using D.refl n y⟩
  constructor
  · intro h; exact le_csSup hbdd h
  · intro h
    exact D.convex_back n hy _ (Nat.sSup_mem hne hbdd) j h

/-- The `F n`-class of `y ∈ P` is exactly `{φ^i y : -off ≤ i ≤ fwd}`. -/
lemma Data.char (n : ℕ) {y : Y} (hy : y ∈ P) (i : ℤ) :
    F n y ((φ ^ i) y) ↔ -(off F φ n y : ℤ) ≤ i ∧ i ≤ fwd F φ n y := by
  rcases le_or_gt 0 i with hi | hi
  · have := D.fwd_spec n hy i.toNat
    rw [show ((i.toNat : ℕ) : ℤ) = i by omega] at this
    rw [this]; omega
  · have := D.off_spec n hy (-i).toNat
    rw [show -(((-i).toNat : ℕ) : ℤ) = i by omega] at this
    rw [this]; omega

/-- Moving inside a class shifts the coordinates. -/
lemma Data.coords_shift (n : ℕ) {y : Y} (hy : y ∈ P) (m : ℤ) (h : F n y ((φ ^ m) y)) :
    (off F φ n ((φ ^ m) y) : ℤ) = off F φ n y + m ∧
      (fwd F φ n ((φ ^ m) y) : ℤ) = fwd F φ n y - m := by
  have hy' : (φ ^ m) y ∈ P := D.zpow_mem m hy
  have key : ∀ i : ℤ, (-(off F φ n ((φ ^ m) y) : ℤ) ≤ i ∧ i ≤ fwd F φ n ((φ ^ m) y)) ↔
      (-(off F φ n y : ℤ) ≤ i + m ∧ i + m ≤ fwd F φ n y) := by
    intro i
    rw [← D.char n hy', ← D.char n hy, ← perm_zpow_add_apply]
    exact ⟨fun h' => D.trans h h', fun h' => D.trans (D.symm h) h'⟩
  have hm := (D.char n hy m).1 h
  have a1 := (key (fwd F φ n ((φ ^ m) y))).1 ⟨by omega, le_refl _⟩
  have a2 := (key (-(off F φ n ((φ ^ m) y) : ℤ))).1 ⟨le_refl _, by omega⟩
  have a3 := (key ((fwd F φ n y : ℤ) - m)).2 ⟨by omega, by omega⟩
  have a4 := (key (-(off F φ n y : ℤ) - m)).2 ⟨by omega, by omega⟩
  omega

lemma Data.len_eq (n : ℕ) {y y' : Y} (hy : y ∈ P) (h : F n y y') :
    off F φ n y' + fwd F φ n y' = off F φ n y + fwd F φ n y := by
  obtain ⟨m, rfl⟩ := D.orbit n y y' h
  have := D.coords_shift n hy m h
  omega

lemma Data.coords_mono (n : ℕ) {y : Y} (hy : y ∈ P) :
    off F φ n y ≤ off F φ (n + 1) y ∧ fwd F φ n y ≤ fwd F φ (n + 1) y := by
  constructor
  · rw [← D.off_spec (n + 1) hy]; exact D.mono _ _ _ ((D.off_spec n hy _).2 le_rfl)
  · rw [← D.fwd_spec (n + 1) hy]; exact D.mono _ _ _ ((D.fwd_spec n hy _).2 le_rfl)

lemma Data.measurableSet_rel (n : ℕ) (i : ℤ) : MeasurableSet {y | F n y ((φ ^ i) y)} := by
  have hm : Measurable fun y : Y => (y, (φ ^ i) y) :=
    measurable_id.prodMk (measurable_perm_zpow φ D.φmeas D.φsymm i)
  exact (D.fber n).meas.preimage hm

lemma Data.measurableSet_off_eq (n j : ℕ) : MeasurableSet (P ∩ {y | off F φ n y = j}) := by
  have : P ∩ {y | off F φ n y = j} =
      P ∩ {y | F n y ((φ ^ (-(j : ℤ))) y)} ∩ {y | F n y ((φ ^ (-((j + 1 : ℕ) : ℤ))) y)}ᶜ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_compl_iff]
    constructor
    · rintro ⟨hy, h⟩
      refine ⟨⟨hy, (D.off_spec n hy j).2 h.ge⟩, fun h' => ?_⟩
      have := (D.off_spec n hy _).1 h'; omega
    · rintro ⟨⟨hy, h1⟩, h2⟩
      refine ⟨hy, ?_⟩
      have a := (D.off_spec n hy j).1 h1
      have b : ¬ (j + 1 ≤ off F φ n y) := fun hb => h2 ((D.off_spec n hy _).2 hb)
      omega
  rw [this]
  exact (D.Pmeas.inter (D.measurableSet_rel n _)).inter (D.measurableSet_rel n _).compl

lemma Data.measurableSet_fwd_eq (n j : ℕ) : MeasurableSet (P ∩ {y | fwd F φ n y = j}) := by
  have : P ∩ {y | fwd F φ n y = j} =
      P ∩ {y | F n y ((φ ^ (j : ℤ)) y)} ∩ {y | F n y ((φ ^ ((j + 1 : ℕ) : ℤ)) y)}ᶜ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_compl_iff]
    constructor
    · rintro ⟨hy, h⟩
      refine ⟨⟨hy, (D.fwd_spec n hy j).2 h.ge⟩, fun h' => ?_⟩
      have := (D.fwd_spec n hy _).1 h'; omega
    · rintro ⟨⟨hy, h1⟩, h2⟩
      refine ⟨hy, ?_⟩
      have a := (D.fwd_spec n hy j).1 h1
      have b : ¬ (j + 1 ≤ fwd F φ n y) := fun hb => h2 ((D.fwd_spec n hy _).2 hb)
      omega
  rw [this]
  exact (D.Pmeas.inter (D.measurableSet_rel n _)).inter (D.measurableSet_rel n _).compl

end Intervals

end Lamplighter
