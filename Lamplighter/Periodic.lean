import Lamplighter.Remap
import Lamplighter.Induce

/-!
# The periodic case, from the free case (CJMST)

Setting: `L` is an action of `A ⋊ ⟨t^k⟩` such that no point is fixed by an element with
nonzero `t`-part, and the stabilizer `B_x = Stab(x) ∩ A` is invariant under `shift k`.

On each piece where a residue set `I ⊆ [0, k)` is maximal with `B_x ∩ A_I = 0`:
* `A_I ⋊ ⟨t^k⟩ ≅ A ⋊ ⟨t^r⟩` (`r = |I|`) acts freely, so its orbit relation is hyperfinite:
  by CJMST through the induced action if `r ≥ 1`, and by interval exhaustion if `r = 0`;
* each `L`-orbit is a finite union of such orbits, by the decomposition `A = W + A_I + B_x`
  with `W` finite.
So JKL applies on each piece.
-/

open MeasureTheory

namespace Lamplighter

set_option linter.unusedSectionVars false

lemma shift_mem_AI {k : ℤ} {I : Finset ℤ} {c : Lamps} (hc : c ∈ AI k I) (m : ℤ) :
    shift (k * m) c ∈ AI k I := by
  intro n hn
  rw [shift_apply] at hn
  have : (n - k * m) % k ∈ I := hc _ hn
  rwa [shift_mul_emod] at this

lemma AI_empty {k : ℤ} {c : Lamps} (hc : c ∈ AI k ∅) : c = 0 := by
  ext n
  by_contra h
  have := hc n h
  simp at this

lemma hyperfiniteOn_empty {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (E : X → X → Prop) : HyperfiniteOn E ∅ := by
  refine ⟨fun _ x y => x = y, fun _ => ⟨⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩,
    measurableSet_diagonal, fun x => ?_⟩, fun _ _ _ h => h, fun x y => ?_⟩
  · exact (Set.finite_singleton x).subset (fun y hy => hy.symm)
  · simp [restrictTo]

namespace LAction

variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {k : ℤ} (L : LAction Y k)

/-- The orbit relation of `A_I ⋊ ⟨t^k⟩`. -/
def relI (I : Finset ℤ) (x y : Y) : Prop :=
  ∃ c ∈ AI k I, ∃ m : ℤ, y = L.act c ((L.T ^ m) x)

lemma relI_isCBER (I : Finset ℤ) : IsCBER (L.relI I) where
  equiv := by
    refine ⟨fun x => ⟨0, (AI k I).zero_mem, 0, by simp [L.act_zero]⟩, ?_, ?_⟩
    · rintro x y ⟨c, hc, m, rfl⟩
      refine ⟨shift (k * -m) c, shift_mem_AI hc _, -m, ?_⟩
      rw [L.Tpow_act, ← L.Tpow_add, L.act_self]
      simp
    · rintro x y z ⟨a, ha, m, rfl⟩ ⟨b, hb, n, rfl⟩
      refine ⟨b + shift (k * n) a, (AI k I).add_mem hb (shift_mem_AI ha n), n + m, ?_⟩
      rw [L.Tpow_act, ← L.Tpow_add, L.act_add]
  meas := by
    have : graph (L.relI I) = ⋃ c : Lamps, ⋃ m : ℤ,
        ({_p : Y × Y | c ∈ AI k I} ∩ {p : Y × Y | p.2 = L.act c ((L.T ^ m) p.1)}) := by
      ext ⟨x, y⟩
      simp only [graph, relI, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨c, hc, m, h⟩; exact ⟨c, m, hc, h⟩
      · rintro ⟨c, m, hc, h⟩; exact ⟨c, hc, m, h⟩
    rw [this]
    exact MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun m =>
      (MeasurableSet.const _).inter (measurableSet_eq_fun measurable_snd
        (((L.meas_act c).comp (L.meas_Tpow m)).comp measurable_fst))
  count x := (Set.countable_range (fun p : Lamps × ℤ => L.act p.1 ((L.T ^ p.2) x))).mono
    (by rintro y ⟨c, -, m, rfl⟩; exact ⟨(c, m), rfl⟩)

lemma relI_orb {I : Finset ℤ} {x y : Y} (h : L.relI I x y) : L.orb x y := by
  obtain ⟨c, -, m, h⟩ := h; exact ⟨c, m, h⟩

/-! ### Stabilizers -/

/-- The stabilizer of `x` in `A`. -/
def stabG (x : Y) : AddSubgroup Lamps where
  carrier := {a | L.act a x = x}
  zero_mem' := L.act_zero x
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [L.act_add, hb, ha]
  neg_mem' := by
    intro a ha
    rwa [neg_eq_of_add_eq_zero_right (lamps_add_self a)]

variable {L}

lemma fix_shift (hstab : ∀ y a, L.act a y = y ↔ L.act a (L.T y) = L.T y) (y : Y) (c : Lamps) :
    L.act (shift k c) y = y ↔ L.act c y = y := by
  rw [hstab y, ← L.comm]
  exact L.T.injective.eq_iff

lemma fix_shift_mul (hstab : ∀ y a, L.act a y = y ↔ L.act a (L.T y) = L.T y) (y : Y) (m : ℤ)
    (c : Lamps) : L.act (shift (k * m) c) y = y ↔ L.act c y = y := by
  induction m using Int.induction_on generalizing c with
  | zero => simp
  | succ n ih =>
    rw [show k * ((n : ℤ) + 1) = k + k * n by ring, ← shift_shift, fix_shift hstab, ih]
  | pred n ih =>
    rw [← fix_shift hstab y, shift_shift, show k + k * (-(n : ℤ) - 1) = k * (-n) by ring, ih]

lemma act_comm' (c a : Lamps) (z : Y) : L.act c (L.act a z) = L.act a (L.act c z) := by
  rw [← L.act_add, ← L.act_add, add_comm]

lemma fix_orb (hstab : ∀ y a, L.act a y = y ↔ L.act a (L.T y) = L.T y) {x y : Y}
    (h : L.orb x y) (c : Lamps) : L.act c x = x ↔ L.act c y = y := by
  obtain ⟨a, m, rfl⟩ := h
  have e1 : L.act c (L.act a ((L.T ^ m) x)) = L.act a ((L.T ^ m) x) ↔
      L.act c ((L.T ^ m) x) = (L.T ^ m) x := by
    rw [act_comm']
    constructor
    · intro h
      have := congrArg (L.act a) h
      rwa [L.act_self, L.act_self] at this
    · intro h; rw [h]
  rw [e1]
  have hc : c = shift (k * m) (shift (k * -m) c) := by
    rw [shift_shift, show k * m + k * -m = 0 by ring, shift_zero']
  conv_rhs => rw [hc]
  rw [← L.Tpow_act, (L.T ^ m).injective.eq_iff]
  exact (fix_shift_mul hstab x (-m) c).symm

/-! ### Pieces -/

variable (L)

/-- `I` is a maximal residue set with `B_x ∩ A_I = 0`. -/
def Good (I : Finset ℤ) (x : Y) : Prop :=
  (∀ i ∈ I, 0 ≤ i ∧ i < k) ∧ (∀ c ∈ AI k I, L.act c x = x → c = 0) ∧
    ∀ j, 0 ≤ j → j < k → j ∉ I →
      ∃ b, L.act b x = x ∧ b ∈ AI k (insert j I) ∧ ∃ n, b n ≠ 0 ∧ n % k = j

lemma measurableSet_good (I : Finset ℤ) : MeasurableSet {x | L.Good I x} := by
  have hfix : ∀ c : Lamps, Measurable fun x => L.act c x = x := fun c =>
    measurableSet_setOf.mp (measurableSet_eq_fun (L.meas_act c) measurable_id)
  apply measurableSet_setOf.mpr
  refine measurable_const.and (Measurable.and ?_ ?_)
  · exact Measurable.forall fun c => measurable_const.imp ((hfix c).imp measurable_const)
  · refine Measurable.forall fun j => measurable_const.imp (measurable_const.imp
      (measurable_const.imp ?_))
    exact Measurable.exists fun b => (hfix b).and measurable_const

variable {L}

lemma good_orb (hstab : ∀ y a, L.act a y = y ↔ L.act a (L.T y) = L.T y) (I : Finset ℤ)
    {x y : Y} (h : L.orb x y) : L.Good I x ↔ L.Good I y := by
  have := fix_orb hstab h
  simp only [Good, this]

lemma exists_good (hk : 0 < k) (x : Y) : ∃ I, L.Good I x := by
  classical
  let P : Finset ℤ → Prop := fun I => ∀ c ∈ AI k I, L.act c x = x → c = 0
  let s := (Finset.Ico 0 k).powerset.filter P
  have hs : s.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,
    fun c hc _ => AI_empty hc⟩⟩
  obtain ⟨I, hI, hmax⟩ := s.exists_maximal hs
  obtain ⟨hI1, hI2⟩ := Finset.mem_filter.mp hI
  have hsub := Finset.mem_powerset.mp hI1
  refine ⟨I, fun i hi => ?_, hI2, ?_⟩
  · have := Finset.mem_Ico.mp (hsub hi); exact this
  intro j hj0 hjk hjI
  by_contra hno
  apply hjI
  have hins : insert j I ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · exact Finset.insert_subset (Finset.mem_Ico.mpr ⟨hj0, hjk⟩) hsub
    · intro c hc hcx
      by_contra hc0
      apply hno
      by_cases hn : ∃ n, c n ≠ 0 ∧ n % k = j
      · exact ⟨c, hcx, hc, hn⟩
      · exfalso
        apply hc0
        apply hI2 c _ hcx
        intro n hn'
        have h1 : n % k ∈ insert j I := hc n hn'
        rcases Finset.mem_insert.mp h1 with h | h
        · exact absurd ⟨n, hn', h⟩ hn
        · exact h
  exact hmax hins (Finset.subset_insert j I) (Finset.mem_insert_self j I)

/-! ### The free sub-action on a piece -/

/-- `A_I ⋊ ⟨t^k⟩`, presented as an action of `A ⋊ ⟨t^r⟩` through `ψ`. -/
noncomputable def subI (L : LAction Y k) (I : Finset ℤ) (hr : 0 < I.card) :
    LAction Y (I.card : ℤ) where
  act a x := L.act (psi (k := k) hr a) x
  act_zero x := by simp [L.act_zero]
  act_add a b x := by simp [L.act_add]
  T := L.T
  meas_act a := L.meas_act _
  meas_T := L.meas_T
  meas_Tsymm := L.meas_Tsymm
  comm a x := by rw [L.comm, psi_shift]

lemma subI_Tpow (I : Finset ℤ) (hr : 0 < I.card) (m : ℤ) : (L.subI I hr).T ^ m = L.T ^ m := rfl

lemma subI_orb (hk : 0 < k) {I : Finset ℤ} (hI : ∀ i ∈ I, 0 ≤ i ∧ i < k) (hr : 0 < I.card)
    (x y : Y) : (L.subI I hr).orb x y ↔ L.relI I x y := by
  constructor
  · rintro ⟨a, m, h⟩
    exact ⟨psi hr a, psi_mem hk hI hr a, m, h⟩
  · rintro ⟨c, hc, m, h⟩
    obtain ⟨a, rfl⟩ := psi_surj hk hI hr hc
    exact ⟨a, m, h⟩

/-- Hyperfiniteness of `A_I ⋊ ⟨t^k⟩` on a piece. -/
lemma hyperfiniteOn_relI (hInt : IntervalExhaustion_Statement) (hC : CJMST_Statement)
    (hk : 0 < k) (hper : ∀ y a (m : ℤ), L.act a ((L.T ^ m) y) = y → m = 0)
    (hstab : ∀ y a, L.act a y = y ↔ L.act a (L.T y) = L.T y) (I : Finset ℤ) :
    HyperfiniteOn (L.relI I) {x | L.Good I x} := by
  set P := {x | L.Good I x}
  have hP : MeasurableSet P := L.measurableSet_good I
  have hPinv : ∀ x y, L.orb x y → (x ∈ P ↔ y ∈ P) := fun x y h => good_orb hstab I h
  have hact : ∀ a x, x ∈ P → L.act a x ∈ P := fun a x hx =>
    (hPinv x _ ⟨a, 0, by simp⟩).1 hx
  have hT : ∀ x, x ∈ P ↔ L.T x ∈ P := fun x => hPinv x _ ⟨0, 1, by simp [L.act_zero]⟩
  rcases Nat.eq_zero_or_pos I.card with h0 | hr
  · -- `r = 0`: the `ℤ`-action of `T`
    have hI : I = ∅ := Finset.card_eq_zero.mp h0
    have heq : L.relI I = fun x y => ∃ m : ℤ, y = (L.T ^ m) x := by
      funext x y
      apply propext
      constructor
      · rintro ⟨c, hc, m, h⟩
        rw [hI] at hc
        rw [AI_empty hc, L.act_zero] at h
        exact ⟨m, h⟩
      · rintro ⟨m, h⟩
        exact ⟨0, (AI k I).zero_mem, m, by rw [L.act_zero]; exact h⟩
    rw [heq]
    refine hyperfiniteOn_zorb hInt L.T L.meas_T L.meas_Tsymm P hP hT ?_
    intro y _ m hm h
    exact hm (hper y 0 m (by rw [L.act_zero]; exact h))
  · -- `r ≥ 1`: CJMST through the induced action
    by_cases hIb : ∀ i ∈ I, 0 ≤ i ∧ i < k
    swap
    · have : P = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hIb hx.1
      rw [this]; exact hyperfiniteOn_empty _
    haveI := hP.standardBorel
    let L' := (L.subI I hr).restrict P hP (fun a x hx => hact _ x hx) hT
    have hfree : ∀ z (a : Lamps) (q : ℤ), L'.act a ((L'.T ^ q) z) = z → a = 0 ∧ q = 0 := by
      intro z a q h
      have h1 := congrArg Subtype.val h
      change L.act (psi (k := k) hr a) ((L'.T ^ q) z : Y) = z at h1
      rw [show ((L'.T ^ q) z : Y) = (L.T ^ q) z from
        LAction.restrict_Tpow _ _ _ _ _ q z] at h1
      have hq := hper _ _ _ h1
      subst hq
      simp only [zpow_zero, Equiv.Perm.coe_one, id] at h1
      refine ⟨psi_injective hk hIb hr ?_, rfl⟩
      rw [map_zero]
      exact z.2.2.1 _ (psi_mem hk hIb hr a) h1
    have hhf := Induce.hyperfinite_free hr L' hC hfree
    apply hyperfiniteOn_of_subtype hP
    have : (fun x y : P => L.relI I x y) = L'.orb := by
      funext x y
      exact propext ((LAction.restrict_orb _ _ _ _ _ x y).trans (subI_orb (L := L) hk hIb hr x y)).symm
    rw [this]; exact hhf

/-- Each piece is hyperfinite, by JKL. -/
lemma hyperfiniteOn_piece (hJKL : JKL_Statement) (hInt : IntervalExhaustion_Statement)
    (hC : CJMST_Statement) (hk : 0 < k) (hper : ∀ y a (m : ℤ), L.act a ((L.T ^ m) y) = y → m = 0)
    (hstab : ∀ y a, L.act a y = y ↔ L.act a (L.T y) = L.T y) (I : Finset ℤ) :
    HyperfiniteOn L.orb {x | L.Good I x} := by
  classical
  set P := {x | L.Good I x}
  have hP : MeasurableSet P := L.measurableSet_good I
  have hPinv : ∀ x y, L.orb x y → (x ∈ P ↔ y ∈ P) := fun x y h => good_orb hstab I h
  apply hJKL Y (restrictTo L.orb P) (restrictTo (L.relI I) P) (L.orb_isCBER.restrict hP)
    ((L.relI_isCBER I).restrict hP) ?_ (hyperfiniteOn_relI hInt hC hk hper hstab I) ?_
  · rintro x y (h | ⟨hx, hy, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx, hy, L.relI_orb h⟩
  · intro x
    by_cases hx : x ∈ P
    swap
    · refine ⟨{x}, fun y hy => ⟨x, Finset.mem_singleton_self x, ?_⟩⟩
      rcases hy with h | ⟨hx', -, -⟩
      · exact Or.inl h
      · exact absurd hx' hx
    have hB : ∀ (m : ℤ) b, b ∈ L.stabG x → shift (k * m) b ∈ L.stabG x := fun m b hb =>
      (fix_shift_mul hstab x m b).2 hb
    obtain ⟨TOP, hdec⟩ := decomp hk (L.stabG x) hB I (fun j h0 h1 h2 => by
      obtain ⟨b, hb, h⟩ := hx.2.2 j h0 h1 h2; exact ⟨b, hb, h⟩)
    refine ⟨((finite_inWin 0 TOP).toFinset).image (fun f => L.act f x), fun y hy => ?_⟩
    rcases hy with rfl | ⟨-, hy, a, m, rfl⟩
    · refine ⟨L.act 0 x, Finset.mem_image.mpr
        ⟨0, (Set.Finite.mem_toFinset _).mpr (inWin_zero 0 TOP), rfl⟩, ?_⟩
      rw [L.act_zero]; exact Or.inl rfl
    · obtain ⟨f, c, b, hf, hc, hb, hdec'⟩ := hdec (shift (k * -m) a)
      refine ⟨L.act f x, Finset.mem_image.mpr ⟨f, (Set.Finite.mem_toFinset _).mpr hf, rfl⟩,
        Or.inr ⟨(hPinv x _ ⟨f, 0, by simp⟩).1 hx, hy, shift (k * m) c, shift_mem_AI hc m, m, ?_⟩⟩
      have ha : a = shift (k * m) (shift (k * -m) a) := by
        rw [shift_shift, show k * m + k * -m = 0 by ring, shift_zero']
      conv_lhs => rw [ha]
      rw [← L.Tpow_act, ← L.Tpow_act]
      congr 1
      rw [hdec', L.act_add, L.act_add, show L.act b x = x from hb]
      exact act_comm' f c x

/-- The periodic case on all of `Y`. -/
theorem periodic_core (hJKL : JKL_Statement) (hInt : IntervalExhaustion_Statement)
    (hC : CJMST_Statement) (hk : 0 < k) (hper : ∀ y a (m : ℤ), L.act a ((L.T ^ m) y) = y → m = 0)
    (hstab : ∀ y a, L.act a y = y ↔ L.act a (L.T y) = L.T y) : Hyperfinite L.orb := by
  classical
  let C : ℕ → Set Y := fun i => {x | L.Good ((Encodable.decode (α := Finset ℤ) i).getD ∅) x}
  refine hyperfinite_of_cover L.orb_equiv C (fun i => L.measurableSet_good _)
    (fun i x y h => good_orb hstab _ h) ?_
    (fun i => hyperfiniteOn_piece hJKL hInt hC hk hper hstab _)
  intro x
  obtain ⟨I, hI⟩ := exists_good hk x
  refine ⟨Encodable.encode I, ?_⟩
  simp only [C, Set.mem_setOf_eq, Encodable.encodek, Option.getD_some]
  exact hI

end LAction

/-- **The periodic case follows from the free case (CJMST).** -/
theorem periodicCase (hJKL : JKL_Statement) (hInt : IntervalExhaustion_Statement)
    (hC : CJMST_Statement) : PeriodicCase_Statement := by
  intro X _ _ k hk L S hS hinv hper hstab
  have hact : ∀ a x, x ∈ S → L.act a x ∈ S := fun a x hx => (hinv x _ ⟨a, 0, by simp⟩).1 hx
  have hT : ∀ x, x ∈ S ↔ L.T x ∈ S := fun x => hinv x _ ⟨0, 1, by simp [L.act_zero]⟩
  haveI := hS.standardBorel
  let L' := L.restrict S hS hact hT
  have hTp : ∀ (m : ℤ) (z : S), ((L'.T ^ m) z : X) = (L.T ^ m) z :=
    fun m z => L.restrict_Tpow S hS hact hT m z
  have h := LAction.periodic_core (L := L') hJKL hInt hC (by exact_mod_cast hk) ?_ ?_
  · apply hyperfiniteOn_of_subtype hS
    have : (fun x y : S => L.orb x y) = L'.orb := by
      funext x y; exact propext (L.restrict_orb S hS hact hT x y).symm
    rw [this]; exact h
  · intro y a m hy
    have h1 := congrArg Subtype.val hy
    change L.act a ((L'.T ^ m) y : X) = y at h1
    have h2 : L.act a ((L.T ^ m) (y : X)) = y := by rw [← hTp]; exact h1
    exact hper y y.2 a m h2
  · intro y a
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact hstab y y.2 a

end Lamplighter
