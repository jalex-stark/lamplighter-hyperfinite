import Lamplighter.Basic

/-!
# Generic facts about hyperfiniteness, and the external inputs

The external results are stated as `Prop`s and passed to the main theorem as
hypotheses. Nothing here is an `axiom`.
-/

open MeasureTheory

namespace Lamplighter

/-- Standard Borel spaces have a measurable diagonal. -/
instance (priority := 100) measurableEq_of_standardBorel {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] : MeasurableEq X := by
  letI := upgradeStandardBorel X
  infer_instance

set_option linter.unusedSectionVars false

section Generic

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

lemma graph_eq_diagonal : graph (fun x y : X => x = y) = Set.diagonal X := rfl

lemma restrictTo_equiv {R : X → X → Prop} (hR : Equivalence R) (S : Set X) :
    Equivalence (restrictTo R S) := by
  refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
  · rintro x y (h | ⟨hx, hy, h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨hy, hx, hR.symm h⟩
  · rintro x y z (rfl | ⟨hx, hy, h1⟩) (rfl | ⟨hy', hz, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hy', hz, h2⟩
    · exact Or.inr ⟨hx, hy, h1⟩
    · exact Or.inr ⟨hx, hz, hR.trans h1 h2⟩

lemma graph_restrictTo (R : X → X → Prop) (S : Set X) :
    graph (restrictTo R S) = Set.diagonal X ∪ ((S ×ˢ S) ∩ graph R) := by
  ext ⟨x, y⟩
  simp [graph, restrictTo, Set.mem_diagonal_iff, and_assoc]

lemma measurableSet_graph_restrictTo {R : X → X → Prop} (hR : MeasurableSet (graph R))
    {S : Set X} (hS : MeasurableSet S) : MeasurableSet (graph (restrictTo R S)) := by
  rw [graph_restrictTo]
  exact measurableSet_diagonal.union ((hS.prod hS).inter hR)

lemma restrictTo_class_subset (R : X → X → Prop) (S : Set X) (x : X) :
    {y | restrictTo R S x y} ⊆ insert x {y | R x y} := by
  rintro y (rfl | ⟨-, -, h⟩)
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ h

lemma IsFBER.restrict {R : X → X → Prop} (hR : IsFBER R) {S : Set X} (hS : MeasurableSet S) :
    IsFBER (restrictTo R S) where
  equiv := restrictTo_equiv hR.equiv S
  meas := measurableSet_graph_restrictTo hR.meas hS
  fin x := ((hR.fin x).insert x).subset (restrictTo_class_subset R S x)

lemma IsCBER.restrict {R : X → X → Prop} (hR : IsCBER R) {S : Set X} (hS : MeasurableSet S) :
    IsCBER (restrictTo R S) where
  equiv := restrictTo_equiv hR.equiv S
  meas := measurableSet_graph_restrictTo hR.meas hS
  count x := ((hR.count x).insert x).mono (restrictTo_class_subset R S x)

lemma Hyperfinite.restrict {E : X → X → Prop} (hE : Hyperfinite E) {S : Set X}
    (hS : MeasurableSet S) : HyperfiniteOn E S := by
  obtain ⟨R, hR, hmono, hex⟩ := hE
  refine ⟨fun n => restrictTo (R n) S, fun n => (hR n).restrict hS, ?_, ?_⟩
  · rintro n x y (h | ⟨hx, hy, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx, hy, hmono n x y h⟩
  · intro x y
    constructor
    · rintro (h | ⟨hx, hy, h⟩)
      · exact ⟨0, Or.inl h⟩
      · obtain ⟨n, hn⟩ := (hex x y).1 h
        exact ⟨n, Or.inr ⟨hx, hy, hn⟩⟩
    · rintro ⟨n, h | ⟨hx, hy, h⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨hx, hy, (hex x y).2 ⟨n, h⟩⟩

lemma restrictTo_restrictTo (E : X → X → Prop) {S S' : Set X} (h : S' ⊆ S) :
    restrictTo (restrictTo E S) S' = restrictTo E S' := by
  funext x y
  apply propext
  constructor
  · rintro (h1 | ⟨hx, hy, h1 | ⟨-, -, h1⟩⟩)
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inr ⟨hx, hy, h1⟩
  · rintro (h1 | ⟨hx, hy, h1⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨hx, hy, Or.inr ⟨h hx, h hy, h1⟩⟩

lemma HyperfiniteOn.mono {E : X → X → Prop} {S S' : Set X} (hE : HyperfiniteOn E S)
    (hS' : MeasurableSet S') (h : S' ⊆ S) : HyperfiniteOn E S' := by
  have := Hyperfinite.restrict hE hS'
  unfold HyperfiniteOn at this
  rwa [restrictTo_restrictTo E h] at this

/-- A countable cover by invariant Borel sets on each of which `E` is hyperfinite. -/
theorem hyperfinite_of_cover {E : X → X → Prop} (hE : Equivalence E) (C : ℕ → Set X)
    (hmeas : ∀ i, MeasurableSet (C i)) (hinv : ∀ i x y, E x y → (x ∈ C i ↔ y ∈ C i))
    (hcov : ∀ x, ∃ i, x ∈ C i) (hhf : ∀ i, HyperfiniteOn E (C i)) : Hyperfinite E := by
  classical
  let idx : X → ℕ := fun x => Nat.find (hcov x)
  let D : ℕ → Set X := fun i => {x | idx x = i}
  have hD : ∀ i, D i = C i ∩ ⋂ j, ⋂ (_ : j < i), (C j)ᶜ := by
    intro i; ext x
    simp only [D, idx, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    rw [Nat.find_eq_iff]
  have hDmeas : ∀ i, MeasurableSet (D i) := by
    intro i; rw [hD i]
    exact (hmeas i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (hmeas j).compl)
  have hDC : ∀ i, D i ⊆ C i := by
    intro i x hx; rw [hD i] at hx; exact hx.1
  have hidx : ∀ x y, E x y → idx x = idx y := by
    intro x y h
    apply le_antisymm
    · exact Nat.find_min' _ ((hinv _ x y h).2 (Nat.find_spec (hcov y)))
    · exact Nat.find_min' _ ((hinv _ x y h).1 (Nat.find_spec (hcov x)))
  have hhfD : ∀ i, HyperfiniteOn E (D i) := fun i => (hhf i).mono (hDmeas i) (hDC i)
  choose Rs hRs hmono hex using hhfD
  refine ⟨fun n x y => idx x = idx y ∧ Rs (idx x) n x y, fun n => ?_, ?_, ?_⟩
  · refine ⟨⟨fun x => ⟨rfl, (hRs _ n).equiv.refl x⟩, ?_, ?_⟩, ?_, ?_⟩
    · rintro x y ⟨h1, h2⟩
      refine ⟨h1.symm, ?_⟩
      rw [← h1]; exact (hRs _ n).equiv.symm h2
    · rintro x y z ⟨h1, h2⟩ ⟨h3, h4⟩
      refine ⟨h1.trans h3, ?_⟩
      rw [← h1] at h4
      exact (hRs _ n).equiv.trans h2 h4
    · have : graph (fun x y => idx x = idx y ∧ Rs (idx x) n x y) =
          ⋃ i, (D i ×ˢ D i) ∩ graph (Rs i n) := by
        ext ⟨x, y⟩
        simp only [graph, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, D]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨idx x, ⟨rfl, h1.symm⟩, h2⟩
        · rintro ⟨i, ⟨rfl, h1⟩, h2⟩; exact ⟨h1.symm, h2⟩
      rw [this]
      exact MeasurableSet.iUnion fun i => ((hDmeas i).prod (hDmeas i)).inter (hRs i n).meas
    · intro x
      exact ((hRs (idx x) n).fin x).subset fun y hy => hy.2
  · rintro n x y ⟨h1, h2⟩
    exact ⟨h1, hmono _ n x y h2⟩
  · intro x y
    constructor
    · intro h
      have h1 := hidx x y h
      obtain ⟨n, hn⟩ := (hex (idx x) x y).1 (Or.inr ⟨rfl, h1.symm, h⟩)
      exact ⟨n, h1, hn⟩
    · rintro ⟨n, h1, h2⟩
      rcases (hex (idx x) x y).2 ⟨n, h2⟩ with h | ⟨-, -, h⟩
      · rw [h]; exact hE.refl y
      · exact h

end Generic

/-! ## External inputs -/

/-- **Jackson–Kechris–Louveau 2002, Prop. 1.3(vii).** If `F ⊆ E` are countable Borel
equivalence relations, `F` is hyperfinite, and every `E`-class is covered by finitely many
`F`-classes, then `E` is hyperfinite. -/
def JKL_Statement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (E F : X → X → Prop),
    IsCBER E → IsCBER F → (∀ x y, F x y → E x y) → Hyperfinite F →
    (∀ x, ∃ s : Finset X, ∀ y, E x y → ∃ z ∈ s, F z y) → Hyperfinite E

/-- **Interval exhaustion for aperiodic Borel automorphisms** (Weiss; Slaman–Steel; via the
vanishing markers of Kechris–Miller, *Topics in orbit equivalence*, Lemma 6.7). On an invariant
Borel set `P` of aperiodic points, the orbit relation of `φ` is an increasing union of finite
Borel equivalence relations whose classes are `φ`-intervals. -/
def IntervalExhaustion_Statement : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (φ : Equiv.Perm Y),
    Measurable φ → Measurable φ.symm → ∀ P : Set Y, MeasurableSet P →
    (∀ y, y ∈ P ↔ φ y ∈ P) → (∀ y ∈ P, ∀ m : ℤ, m ≠ 0 → (φ ^ m) y ≠ y) →
    ∃ F : ℕ → Y → Y → Prop, (∀ n, IsFBER (F n)) ∧ (∀ n y y', F n y y' → F (n + 1) y y') ∧
      (∀ n y y', F n y y' → ∃ m : ℤ, y' = (φ ^ m) y) ∧
      (∀ n, ∀ y ∈ P, ∀ j : ℕ, F n y ((φ ^ (j : ℤ)) y) → ∀ i ≤ j, F n y ((φ ^ (i : ℤ)) y)) ∧
      (∀ y ∈ P, ∀ m : ℤ, ∃ n, F n y ((φ ^ m) y))

/-- **The periodic-stabilizer case (Step 3 of the paper proof).** A Borel action of
`Γ_k = A ⋊ ⟨t^k⟩` whose stabilizers lie in `A` and are normal in `Γ_k` is hyperfinite.
On paper this follows from the free case of Conley–Jackson–Marks–Seward–Tucker-Drob
(arXiv:2009.06721, Cor. 7.4) plus the structure theory of modules over `𝔽₂[s, s⁻¹]`. -/
def PeriodicCase_Statement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (k : ℕ), 0 < k →
    ∀ (L : LAction X k) (S : Set X), MeasurableSet S →
    (∀ x y, L.orb x y → (x ∈ S ↔ y ∈ S)) →
    (∀ x ∈ S, ∀ (a : Lamps) (m : ℤ), L.act a ((L.T ^ m) x) = x → m = 0) →
    (∀ x ∈ S, ∀ a, L.act a x = x ↔ L.act a (L.T x) = L.T x) →
    HyperfiniteOn L.orb S

end Lamplighter
