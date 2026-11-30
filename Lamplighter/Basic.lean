import Mathlib

/-!
# Basic definitions: hyperfiniteness and lamplighter actions

A Borel action of the lamplighter group `ℤ₂ ≀ ℤ = A ⋊ ⟨t⟩` on `X` is encoded as:
* an additive action of the lamp group `A = ℤ →₀ ZMod 2` on `X`,
* a permutation `T` of `X` (the action of `t`),
all measurable, with the covariance law `T (a • x) = (shift k a) • (T x)`.

`k = 1` is the lamplighter group itself. General `k` encodes the index-`k`
subgroup `A ⋊ ⟨t^k⟩`.
-/

open MeasureTheory

namespace Lamplighter

/-! ## Equivalence relations -/

section Relations

variable {X : Type*} [MeasurableSpace X]

/-- The graph of a relation, as a subset of `X × X`. -/
def graph (R : X → X → Prop) : Set (X × X) := {p | R p.1 p.2}

/-- A finite Borel equivalence relation: Borel graph and finite classes. -/
structure IsFBER (R : X → X → Prop) : Prop where
  equiv : Equivalence R
  meas : MeasurableSet (graph R)
  fin : ∀ x, {y | R x y}.Finite

/-- A countable Borel equivalence relation. -/
structure IsCBER (R : X → X → Prop) : Prop where
  equiv : Equivalence R
  meas : MeasurableSet (graph R)
  count : ∀ x, {y | R x y}.Countable

/-- `E` is hyperfinite if it is an increasing union of finite Borel equivalence relations. -/
def Hyperfinite (E : X → X → Prop) : Prop :=
  ∃ R : ℕ → X → X → Prop, (∀ n, IsFBER (R n)) ∧ (∀ n x y, R n x y → R (n + 1) x y) ∧
    (∀ x y, E x y ↔ ∃ n, R n x y)

/-- The restriction of `E` to `S`, extended by equality off `S`. -/
def restrictTo (E : X → X → Prop) (S : Set X) : X → X → Prop :=
  fun x y => x = y ∨ (x ∈ S ∧ y ∈ S ∧ E x y)

/-- `E` is hyperfinite on `S`. -/
def HyperfiniteOn (E : X → X → Prop) (S : Set X) : Prop := Hyperfinite (restrictTo E S)

end Relations

/-! ## The lamp group and the shift -/

/-- The lamp group `A = ⊕_{i ∈ ℤ} ℤ/2`. -/
abbrev Lamps := ℤ →₀ ZMod 2

/-- The shift by `d`: `(shift d a) i = a (i - d)`, so supports move by `+d`. -/
noncomputable def shift (d : ℤ) : Lamps ≃+ Lamps := Finsupp.domCongr (Equiv.addRight d)

@[simp] lemma shift_apply (d : ℤ) (a : Lamps) (i : ℤ) : shift d a i = a (i - d) := by
  simp [shift, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, sub_eq_add_neg]

@[simp] lemma shift_shift (d e : ℤ) (a : Lamps) : shift d (shift e a) = shift (d + e) a := by
  ext i; simp only [shift_apply]; congr 1; ring

@[simp] lemma shift_zero' (a : Lamps) : shift 0 a = a := by
  ext i; simp

/-- `a` is supported in the window `[l, u]`. -/
def InWin (l u : ℤ) (a : Lamps) : Prop := ∀ i, a i ≠ 0 → l ≤ i ∧ i ≤ u

lemma InWin.add {l u : ℤ} {a b : Lamps} (ha : InWin l u a) (hb : InWin l u b) :
    InWin l u (a + b) := by
  intro i hi
  by_cases h : a i = 0
  · have : b i ≠ 0 := by simpa [h] using hi
    exact hb i this
  · exact ha i h

lemma InWin.shift {l u : ℤ} {a : Lamps} (ha : InWin l u a) (d : ℤ) :
    InWin (l + d) (u + d) (shift d a) := by
  intro i hi
  rw [shift_apply] at hi
  have := ha _ hi
  constructor <;> linarith [this.1, this.2]

lemma InWin.mono {l u l' u' : ℤ} {a : Lamps} (ha : InWin l u a) (hl : l' ≤ l) (hu : u ≤ u') :
    InWin l' u' a := fun i hi => ⟨le_trans hl (ha i hi).1, le_trans (ha i hi).2 hu⟩

lemma exists_inWin (a : Lamps) : ∃ B : ℕ, InWin (-(B : ℤ)) B a := by
  refine ⟨a.support.sup Int.natAbs, fun i hi => ?_⟩
  have hmem : i ∈ a.support := Finsupp.mem_support_iff.mpr hi
  have : i.natAbs ≤ a.support.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hmem
  have h1 : (i.natAbs : ℤ) ≤ (a.support.sup Int.natAbs : ℕ) := by exact_mod_cast this
  constructor <;> cases Int.natAbs_eq i <;> omega

lemma finite_inWin (l u : ℤ) : {a : Lamps | InWin l u a}.Finite := by
  -- inject into functions on the finite set `[l, u]`
  let S : Finset ℤ := Finset.Icc l u
  let f : Lamps → (S → ZMod 2) := fun a i => a i
  apply Set.Finite.of_finite_image (f := f) (Set.toFinite _)
  intro a ha b hb hab
  ext i
  by_cases hi : i ∈ S
  · exact congrFun hab ⟨i, hi⟩
  · have hai : a i = 0 := by
      by_contra h
      exact hi (Finset.mem_Icc.mpr (ha i h))
    have hbi : b i = 0 := by
      by_contra h
      exact hi (Finset.mem_Icc.mpr (hb i h))
    rw [hai, hbi]

/-! ## Lamplighter actions -/

/-- A Borel action of `A ⋊ ⟨t^k⟩` on `X`. -/
structure LAction (X : Type*) [MeasurableSpace X] (k : ℤ) where
  act : Lamps → X → X
  act_zero : ∀ x, act 0 x = x
  act_add : ∀ a b x, act (a + b) x = act a (act b x)
  T : Equiv.Perm X
  meas_act : ∀ a, Measurable (act a)
  meas_T : Measurable T
  meas_Tsymm : Measurable T.symm
  comm : ∀ a x, T (act a x) = act (shift k a) (T x)

namespace LAction

variable {X : Type*} [MeasurableSpace X] {k : ℤ} (L : LAction X k)

/-- The orbit equivalence relation. -/
def orb (x y : X) : Prop := ∃ (a : Lamps) (m : ℤ), y = L.act a ((L.T ^ m) x)

/-- The orbit relation of the lamp subgroup `A`. -/
def orbA (x y : X) : Prop := ∃ a : Lamps, y = L.act a x

lemma act_self (a : Lamps) (x : X) : L.act a (L.act a x) = x := by
  rw [← L.act_add]
  have : a + a = 0 := by ext i; simp [CharTwo.add_self_eq_zero]
  rw [this, L.act_zero]

lemma Tinv_act (a : Lamps) (x : X) :
    (L.T⁻¹) (L.act a x) = L.act (shift (-k) a) ((L.T⁻¹) x) := by
  apply L.T.injective
  rw [L.comm]
  simp

lemma Tpow_act (m : ℤ) (a : Lamps) (x : X) :
    (L.T ^ m) (L.act a x) = L.act (shift (k * m) a) ((L.T ^ m) x) := by
  induction m using Int.induction_on generalizing a x with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, L.comm, ih, shift_shift,
      show k * ((n : ℤ) + 1) = k * n + k by ring]
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Tinv_act, ih, shift_shift,
      show k * (-(n : ℤ) - 1) = k * -n + -k by ring]

lemma meas_Tpow (m : ℤ) : Measurable (L.T ^ m : Equiv.Perm X) := by
  induction m using Int.induction_on with
  | zero => simpa using measurable_id
  | succ n ih =>
    rw [zpow_add_one]
    exact ih.comp L.meas_T
  | pred n ih =>
    rw [zpow_sub_one]
    exact ih.comp L.meas_Tsymm

lemma Tpow_add (m n : ℤ) (x : X) : (L.T ^ (m + n)) x = (L.T ^ m) ((L.T ^ n) x) := by
  rw [zpow_add, Equiv.Perm.mul_apply]

lemma orb_refl (x : X) : L.orb x x := ⟨0, 0, by simp [L.act_zero]⟩

lemma orb_symm {x y : X} (h : L.orb x y) : L.orb y x := by
  obtain ⟨a, m, rfl⟩ := h
  refine ⟨shift (k * -m) a, -m, ?_⟩
  rw [L.Tpow_act, ← L.Tpow_add, L.act_self]
  simp

lemma orb_trans {x y z : X} (h1 : L.orb x y) (h2 : L.orb y z) : L.orb x z := by
  obtain ⟨a, m, rfl⟩ := h1
  obtain ⟨b, n, rfl⟩ := h2
  refine ⟨b + shift (k * n) a, n + m, ?_⟩
  rw [L.Tpow_act, ← L.Tpow_add, L.act_add]

lemma orb_equiv : Equivalence L.orb := ⟨L.orb_refl, L.orb_symm, L.orb_trans⟩

end LAction

end Lamplighter
