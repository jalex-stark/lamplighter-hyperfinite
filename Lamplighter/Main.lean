import Lamplighter.Step1
import Lamplighter.Step2

/-!
# Main theorem

Every Borel action of the lamplighter group `ℤ₂ ≀ ℤ` on a standard Borel space has a
hyperfinite orbit equivalence relation. The proof assumes:
* `JKL_Statement` (Jackson–Kechris–Louveau),
* `IntervalExhaustion_Statement` (Weiss / Slaman–Steel / Kechris–Miller),
* `PeriodicCase_Statement` (stabilizers in `A` and normal in `Γ_k`; this is the CJMST free case
  plus algebra).
-/

open MeasureTheory

namespace Lamplighter

set_option linter.unusedSectionVars false

/-- The space of subsets of `A`, as indicator functions. -/
abbrev SubA := Lamps → Bool

/-- The shift acting on subsets of `A`: `(φ B) = σ B`. -/
noncomputable def phi : Equiv.Perm SubA where
  toFun f a := f (shift (-1) a)
  invFun f a := f (shift 1 a)
  left_inv f := by funext a; simp
  right_inv f := by funext a; simp

lemma measurable_phi : Measurable phi :=
  measurable_pi_lambda _ fun a => measurable_pi_apply _

lemma measurable_phi_symm : Measurable phi.symm :=
  measurable_pi_lambda _ fun a => measurable_pi_apply _

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (L : LAction X 1)

namespace LAction

open Classical in
/-- The stabilizer map `x ↦ Stab(x) ∩ A`. -/
noncomputable def stab (x : X) : SubA := fun a => decide (L.act a x = x)

lemma measurable_stab : Measurable L.stab := by
  refine measurable_pi_lambda _ fun a => measurable_to_bool ?_
  have : (fun x => L.stab x a) ⁻¹' {true} = {x | L.act a x = x} := by
    ext x; simp [stab]
  rw [this]; exact measurableSet_eq_fun (L.meas_act a) measurable_id

lemma stab_T (x : X) : L.stab (L.T x) = phi (L.stab x) := by
  funext a
  simp only [stab, phi, Equiv.coe_fn_mk]
  apply decide_eq_decide.mpr
  have h : L.act a (L.T x) = L.T (L.act (shift (-1) a) x) := by
    rw [L.comm, shift_shift]; simp
  rw [h, L.T.injective.eq_iff]

lemma act_comm (a b : Lamps) (x : X) : L.act a (L.act b x) = L.act b (L.act a x) := by
  rw [← L.act_add, ← L.act_add, add_comm]

lemma stab_act (b : Lamps) (x : X) : L.stab (L.act b x) = L.stab x := by
  funext a
  simp only [stab]
  apply decide_eq_decide.mpr
  rw [L.act_comm]
  constructor
  · intro h
    have := congrArg (L.act b) h
    rwa [L.act_self, L.act_self] at this
  · intro h; rw [h]

/-- The set where some stabilizer element moves the lamplighter. -/
def X1 : Set X := {x | ∃ (a : Lamps) (m : ℤ), m ≠ 0 ∧ L.act a ((L.T ^ m) x) = x}

lemma measurableSet_X1 : MeasurableSet L.X1 := by
  have : L.X1 = ⋃ (a : Lamps) (m : ℤ) (_ : m ≠ 0), {x | L.act a ((L.T ^ m) x) = x} := by
    ext x; simp [X1]
  rw [this]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun _ => L.measurableSet_fix a m

lemma X1_of_orb {x y : X} (h : L.orb x y) (hx : x ∈ L.X1) : y ∈ L.X1 := by
  obtain ⟨a, m, rfl⟩ := h
  obtain ⟨b, n, hn, hb⟩ := hx
  have hTn : (L.T ^ n) x = L.act b x := by
    have := congrArg (L.act b) hb; rwa [L.act_self] at this
  -- `T^n y = c • y`
  refine ⟨shift (1 * n) a + shift (1 * m) b + a, n, hn, ?_⟩
  have rhs : L.act (shift (1 * n) a + shift (1 * m) b + a) (L.act a ((L.T ^ m) x)) =
      L.act (shift (1 * n) a) (L.act (shift (1 * m) b) ((L.T ^ m) x)) := by
    rw [L.act_add, L.act_self, L.act_add]
  have lhs : (L.T ^ n) (L.act a ((L.T ^ m) x)) =
      L.act (shift (1 * n) a) (L.act (shift (1 * m) b) ((L.T ^ m) x)) := by
    rw [L.Tpow_act, ← L.Tpow_add, add_comm n m, L.Tpow_add, hTn, L.Tpow_act]
  rw [lhs, ← rhs, L.act_self]

lemma X1_inv {x y : X} (h : L.orb x y) : x ∈ L.X1 ↔ y ∈ L.X1 :=
  ⟨L.X1_of_orb h, L.X1_of_orb (L.orb_symm h)⟩

end LAction

/-- The aperiodic subsets of `A`. -/
def Aper : Set SubA := {f | ∀ m : ℤ, m ≠ 0 → (phi ^ m) f ≠ f}

lemma measurableSet_aper : MeasurableSet Aper := by
  have : Aper = ⋂ (m : ℤ) (_ : m ≠ 0), {f | (phi ^ m) f = f}ᶜ := by
    ext f; simp [Aper]
  rw [this]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    (measurableSet_eq_fun (measurable_perm_zpow phi measurable_phi measurable_phi_symm m)
      measurable_id).compl

lemma phi_zpow_comm (m j : ℤ) (f : SubA) :
    (phi ^ m) ((phi ^ j) f) = (phi ^ j) ((phi ^ m) f) := by
  rw [← perm_zpow_add_apply, ← perm_zpow_add_apply, add_comm]

lemma aper_inv (f : SubA) : f ∈ Aper ↔ phi f ∈ Aper := by
  have h1 : ∀ m : ℤ, (phi ^ m) (phi f) = phi ((phi ^ m) f) := by
    intro m
    have := phi_zpow_comm m 1 f
    simpa using this
  simp only [Aper]
  constructor
  · intro h m hm heq
    rw [h1, phi.injective.eq_iff] at heq
    exact h m hm heq
  · intro h m hm heq
    apply h m hm
    rw [h1, heq]

lemma stab_zpow (m : ℤ) : ∀ x, L.stab ((L.T ^ m) x) = (phi ^ m) (L.stab x) := by
  induction m using Int.induction_on with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, L.stab_T]
  | pred n ih =>
    intro x
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    congr 1
    apply phi.injective
    rw [← L.stab_T]; simp

lemma stab_orb {x y : X} (h : L.orb x y) : ∃ m : ℤ, L.stab y = (phi ^ m) (L.stab x) := by
  obtain ⟨a, m, rfl⟩ := h
  exact ⟨m, by rw [L.stab_act, stab_zpow]⟩

/-- `Γ_K = A ⋊ ⟨t^K⟩` acting on `X`. -/
noncomputable def subAction (K : ℕ) : LAction X K where
  act := L.act
  act_zero := L.act_zero
  act_add := L.act_add
  T := L.T ^ (K : ℤ)
  meas_act := L.meas_act
  meas_T := L.meas_Tpow K
  meas_Tsymm := by
    have : ((L.T ^ (K : ℤ)).symm : X → X) = ((L.T ^ (-(K : ℤ)) : Equiv.Perm X) : X → X) := by
      rw [zpow_neg]; rfl
    rw [this]; exact L.meas_Tpow _
  comm a x := by rw [L.Tpow_act, one_mul]

lemma subAction_orb (K : ℕ) {x y : X} :
    (subAction L K).orb x y ↔ ∃ (a : Lamps) (q : ℤ), y = L.act a ((L.T ^ ((K : ℤ) * q)) x) := by
  simp only [LAction.orb, subAction, zpow_mul]

/-- **Step 3 reduction**: periodic stabilizers, via `Γ_K` and JKL. -/
theorem step3 (hJKL : JKL_Statement) (hPer : PeriodicCase_Statement) (K : ℕ) (hK : 0 < K)
    (S : Set X) (hS : MeasurableSet S) (hinv : ∀ x y, L.orb x y → (x ∈ S ↔ y ∈ S))
    (hX1 : ∀ x ∈ S, x ∉ L.X1) (hper : ∀ x ∈ S, (phi ^ (K : ℤ)) (L.stab x) = L.stab x) :
    HyperfiniteOn L.orb S := by
  classical
  let L' := subAction L K
  have hsub : ∀ x y, L'.orb x y → L.orb x y := by
    intro x y h
    obtain ⟨a, q, rfl⟩ := (subAction_orb L K).1 h
    exact ⟨a, K * q, rfl⟩
  have hF : HyperfiniteOn L'.orb S := by
    apply hPer X K hK L' S hS
    · intro x y h; exact hinv x y (hsub x y h)
    · intro x hx a m hfix
      by_contra hm
      apply hX1 x hx
      exact ⟨a, K * m, mul_ne_zero (by exact_mod_cast hK.ne') hm,
        by simpa [L', subAction, zpow_mul] using hfix⟩
    · intro x hx a
      have h1 := congrFun (hper x hx) a
      rw [← stab_zpow] at h1
      simp only [LAction.stab, decide_eq_decide] at h1
      exact h1.symm
  apply hJKL X (restrictTo L.orb S) (restrictTo L'.orb S) (L.orb_isCBER.restrict hS)
    (L'.orb_isCBER.restrict hS)
  · rintro x y (h | ⟨hx, hy, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx, hy, hsub x y h⟩
  · exact hF
  · intro x
    by_cases hx : x ∈ S
    · refine ⟨(Finset.range K).image (fun j : ℕ => (L.T ^ (j : ℤ)) x), ?_⟩
      rintro y (h | ⟨-, hy, a, m, rfl⟩)
      · exact ⟨x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hK, by simp⟩, Or.inl h⟩
      · set q := m / (K : ℤ)
        set j := m % (K : ℤ)
        have hj0 : 0 ≤ j := Int.emod_nonneg _ (by omega)
        have hjK : j < K := Int.emod_lt_of_pos _ (by omega)
        have hm : m = (K : ℤ) * q + j := by have := Int.emod_add_ediv m K; linarith
        refine ⟨(L.T ^ (j.toNat : ℤ)) x,
          Finset.mem_image.mpr ⟨j.toNat, Finset.mem_range.mpr (by omega), rfl⟩,
          Or.inr ⟨(hinv x _ ⟨0, j.toNat, by simp [L.act_zero]⟩).1 hx, hy, ?_⟩⟩
        rw [subAction_orb]
        refine ⟨a, q, ?_⟩
        rw [show ((j.toNat : ℕ) : ℤ) = j by omega, hm, L.Tpow_add]
    · refine ⟨{x}, ?_⟩
      rintro y (h | ⟨hx', -, -⟩)
      · exact ⟨x, Finset.mem_singleton_self _, Or.inl h⟩
      · exact absurd hx' hx

/-- The three-way cover. -/
def cover : ℕ → Set X
  | 0 => L.X1
  | 1 => {x | L.stab x ∈ Aper}
  | (k + 2) => {x | x ∉ L.X1 ∧ (phi ^ ((k + 1 : ℕ) : ℤ)) (L.stab x) = L.stab x}

/-- **Main theorem.** Every Borel action of `ℤ₂ ≀ ℤ` is hyperfinite. -/
theorem main (hJKL : JKL_Statement) (hInt : IntervalExhaustion_Statement)
    (hPer : PeriodicCase_Statement) : Hyperfinite L.orb := by
  classical
  have hPmeas := measurableSet_aper
  obtain ⟨F, hFb, hFm, hFo, hFc, hFe⟩ := hInt SubA phi measurable_phi measurable_phi_symm Aper
    hPmeas aper_inv (fun f hf => hf)
  have D : Intervals.Data phi F Aper :=
    ⟨measurable_phi, measurable_phi_symm, hPmeas, aper_inv, fun f hf => hf, hFb, hFm, hFo, hFc,
      hFe⟩
  have hstab_inv : ∀ (K : ℤ) (x y : X), L.orb x y →
      ((phi ^ K) (L.stab x) = L.stab x ↔ (phi ^ K) (L.stab y) = L.stab y) := by
    intro K x y h
    obtain ⟨m, hm⟩ := stab_orb L h
    rw [hm, phi_zpow_comm, (phi ^ m).injective.eq_iff]
  have haper_inv : ∀ x y, L.orb x y → (L.stab x ∈ Aper ↔ L.stab y ∈ Aper) := by
    intro x y h
    simp only [Aper]
    exact forall_congr' fun m => imp_congr_right fun _ => not_congr (hstab_inv m x y h)
  apply hyperfinite_of_cover L.orb_equiv (cover L)
  · intro i
    match i with
    | 0 => exact L.measurableSet_X1
    | 1 => exact L.measurable_stab hPmeas
    | (k + 2) =>
      exact L.measurableSet_X1.compl.inter (measurableSet_eq_fun
        ((measurable_perm_zpow phi measurable_phi measurable_phi_symm _).comp
          L.measurable_stab) L.measurable_stab)
  · intro i x y h
    match i with
    | 0 => exact L.X1_inv h
    | 1 => exact haper_inv x y h
    | (k + 2) =>
      exact and_congr (not_congr (L.X1_inv h)) (hstab_inv _ x y h)
  · intro x
    by_cases h1 : x ∈ L.X1
    · exact ⟨0, h1⟩
    by_cases h2 : L.stab x ∈ Aper
    · exact ⟨1, h2⟩
    simp only [Aper, Set.mem_setOf_eq, not_forall, not_not] at h2
    obtain ⟨m, hm, hfix⟩ := h2
    refine ⟨m.natAbs - 1 + 2, h1, ?_⟩
    rw [show m.natAbs - 1 + 1 = m.natAbs by omega, Int.natCast_natAbs]
    rcases abs_choice m with habs | habs <;> rw [habs]
    · exact hfix
    · rw [zpow_neg]
      conv_lhs => rw [← hfix]
      simp
  · intro i
    match i with
    | 0 => exact step1 hJKL L L.X1 L.measurableSet_X1 (fun x y h => L.X1_inv h) (fun x hx => hx)
    | 1 =>
      let U : Setup X SubA := ⟨L, phi, F, Aper, L.stab, {x | L.stab x ∈ Aper}⟩
      have hU : U.Good :=
        ⟨D, L.measurable_stab, L.stab_T, L.stab_act, L.measurable_stab hPmeas, by intro x hx; exact hx⟩
      exact Setup.step2 hU
    | (k + 2) =>
      exact step3 L hJKL hPer (k + 1) (by omega) _
        (L.measurableSet_X1.compl.inter (measurableSet_eq_fun
          ((measurable_perm_zpow phi measurable_phi measurable_phi_symm _).comp
            L.measurable_stab) L.measurable_stab))
        (fun x y h => and_congr (not_congr (L.X1_inv h)) (hstab_inv _ x y h))
        (fun x hx => hx.1) (fun x hx => hx.2)

end Lamplighter
