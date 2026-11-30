import Lamplighter.Step1

/-!
# Transfer lemmas

* pull hyperfiniteness back along a measurable injection,
* go from hyperfiniteness on a subtype to `HyperfiniteOn`,
* restrict an action to an invariant Borel set,
* aperiodic `ℤ`-actions are hyperfinite, via interval exhaustion.
-/

open MeasureTheory

namespace Lamplighter

set_option linter.unusedSectionVars false

/-- Pull hyperfiniteness back along a measurable injection. -/
lemma hyperfinite_pullback {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] (f : Z → W)
    (hf : Measurable f) (hinj : Function.Injective f) {E : Z → Z → Prop} {E' : W → W → Prop}
    (hE : ∀ x y, E x y ↔ E' (f x) (f y)) (h : Hyperfinite E') : Hyperfinite E := by
  obtain ⟨R, hR, hmono, hex⟩ := h
  refine ⟨fun n x y => R n (f x) (f y), fun n => ⟨⟨fun x => (hR n).equiv.refl _,
    fun h => (hR n).equiv.symm h, fun h1 h2 => (hR n).equiv.trans h1 h2⟩, ?_, ?_⟩,
    fun n x y h => hmono n _ _ h, fun x y => by rw [hE]; exact hex _ _⟩
  · exact (hR n).meas.preimage ((hf.comp measurable_fst).prodMk (hf.comp measurable_snd))
  · intro x
    exact ((hR n).fin (f x)).preimage hinj.injOn

section Subtype

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]

/-- Hyperfinite on the subtype gives `HyperfiniteOn`. -/
lemma hyperfiniteOn_of_subtype {E : X → X → Prop} {S : Set X} (hS : MeasurableSet S)
    (h : Hyperfinite (fun x y : S => E x y)) : HyperfiniteOn E S := by
  classical
  obtain ⟨R, hR, hmono, hex⟩ := h
  let R' : ℕ → X → X → Prop := fun n x y =>
    x = y ∨ ∃ (hx : x ∈ S) (hy : y ∈ S), R n ⟨x, hx⟩ ⟨y, hy⟩
  have hemb : MeasurableEmbedding (Prod.map ((↑) : S → X) ((↑) : S → X)) :=
    (MeasurableEmbedding.subtype_coe hS).prodMap (MeasurableEmbedding.subtype_coe hS)
  refine ⟨R', fun n => ⟨⟨fun x => Or.inl rfl, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · rintro x y (h | ⟨hx, hy, h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨hy, hx, (hR n).equiv.symm h⟩
  · rintro x y z (rfl | ⟨hx, hy, h1⟩) (rfl | ⟨hy', hz, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hy', hz, h2⟩
    · exact Or.inr ⟨hx, hy, h1⟩
    · exact Or.inr ⟨hx, hz, (hR n).equiv.trans h1 h2⟩
  · have : graph (R' n) = Set.diagonal X ∪ Prod.map ((↑) : S → X) ((↑) : S → X) '' graph (R n) := by
      ext ⟨x, y⟩
      simp only [graph, R', Set.mem_setOf_eq, Set.mem_union, Set.mem_diagonal_iff,
        Set.mem_image, Prod.exists, Prod.map, Prod.mk.injEq]
      constructor
      · rintro (h | ⟨hx, hy, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨⟨x, hx⟩, ⟨y, hy⟩, h, rfl, rfl⟩
      · rintro (h | ⟨⟨x', hx⟩, ⟨y', hy⟩, h, rfl, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hx, hy, h⟩
    rw [this]
    exact measurableSet_diagonal.union (hemb.measurableSet_image' (hR n).meas)
  · intro x
    by_cases hx : x ∈ S
    · apply (((hR n).fin ⟨x, hx⟩).image ((↑) : S → X)).insert x |>.subset
      rintro y (h | ⟨hx', hy, h⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨⟨y, hy⟩, h, rfl⟩
    · apply (Set.finite_singleton x).subset
      rintro y (h | ⟨hx', -, -⟩)
      · exact h.symm
      · exact absurd hx' hx
  · rintro n x y (h | ⟨hx, hy, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx, hy, hmono n _ _ h⟩
  · intro x y
    constructor
    · rintro (h | ⟨hx, hy, h⟩)
      · exact ⟨0, Or.inl h⟩
      · obtain ⟨n, hn⟩ := (hex ⟨x, hx⟩ ⟨y, hy⟩).1 h
        exact ⟨n, Or.inr ⟨hx, hy, hn⟩⟩
    · rintro ⟨n, h | ⟨hx, hy, h⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨hx, hy, (hex ⟨x, hx⟩ ⟨y, hy⟩).2 ⟨n, h⟩⟩

/-- Restrict an action to an invariant Borel set. -/
noncomputable def LAction.restrict {k : ℤ} (L : LAction X k) (S : Set X) (hS : MeasurableSet S)
    (hact : ∀ a x, x ∈ S → L.act a x ∈ S) (hT : ∀ x, x ∈ S ↔ L.T x ∈ S) : LAction S k where
  act a x := ⟨L.act a x, hact a x x.2⟩
  act_zero x := Subtype.ext (L.act_zero x)
  act_add a b x := Subtype.ext (L.act_add a b x)
  T := L.T.subtypePerm fun x => (hT x).symm
  meas_act a := ((L.meas_act a).comp measurable_subtype_coe).subtype_mk
  meas_T := (L.meas_T.comp measurable_subtype_coe).subtype_mk
  meas_Tsymm := (L.meas_Tsymm.comp measurable_subtype_coe).subtype_mk
  comm a x := Subtype.ext (L.comm a x)

lemma LAction.restrict_Tpow {k : ℤ} (L : LAction X k) (S : Set X) (hS : MeasurableSet S)
    (hact : ∀ a x, x ∈ S → L.act a x ∈ S) (hT : ∀ x, x ∈ S ↔ L.T x ∈ S) (m : ℤ) (x : S) :
    (((L.restrict S hS hact hT).T ^ m) x : X) = (L.T ^ m) x := by
  simp only [LAction.restrict, Equiv.Perm.subtypePerm_zpow]
  rfl

lemma LAction.restrict_orb {k : ℤ} (L : LAction X k) (S : Set X) (hS : MeasurableSet S)
    (hact : ∀ a x, x ∈ S → L.act a x ∈ S) (hT : ∀ x, x ∈ S ↔ L.T x ∈ S) (x y : S) :
    (L.restrict S hS hact hT).orb x y ↔ L.orb x y := by
  constructor
  · rintro ⟨a, m, rfl⟩
    refine ⟨a, m, ?_⟩
    change L.act a _ = _
    rw [L.restrict_Tpow S hS hact hT]
  · rintro ⟨a, m, h⟩
    refine ⟨a, m, Subtype.ext ?_⟩
    change (y : X) = L.act a _
    rw [L.restrict_Tpow S hS hact hT]; exact h

end Subtype

/-- Aperiodic `ℤ`-actions are hyperfinite, from interval exhaustion. -/
lemma hyperfiniteOn_zorb (hInt : IntervalExhaustion_Statement) {Y : Type} [MeasurableSpace Y]
    [StandardBorelSpace Y] (φ : Equiv.Perm Y) (h1 : Measurable φ) (h2 : Measurable φ.symm)
    (P : Set Y) (hP : MeasurableSet P) (hinv : ∀ y, y ∈ P ↔ φ y ∈ P)
    (haper : ∀ y ∈ P, ∀ m : ℤ, m ≠ 0 → (φ ^ m) y ≠ y) :
    HyperfiniteOn (fun x y => ∃ m : ℤ, y = (φ ^ m) x) P := by
  obtain ⟨F, hFb, hFm, hFo, -, hFe⟩ := hInt Y φ h1 h2 P hP hinv haper
  refine ⟨fun n => restrictTo (F n) P, fun n => (hFb n).restrict hP, ?_, ?_⟩
  · rintro n x y (h | ⟨hx, hy, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx, hy, hFm n x y h⟩
  · intro x y
    constructor
    · rintro (h | ⟨hx, hy, m, rfl⟩)
      · exact ⟨0, Or.inl h⟩
      · obtain ⟨n, hn⟩ := hFe x hx m
        exact ⟨n, Or.inr ⟨hx, hy, hn⟩⟩
    · rintro ⟨n, h | ⟨hx, hy, h⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨hx, hy, hFo n x y h⟩

end Lamplighter
