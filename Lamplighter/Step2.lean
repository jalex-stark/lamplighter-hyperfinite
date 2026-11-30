import Lamplighter.Intervals

/-!
# Step 2: actions with a free `ℤ`-factor

Suppose the lamplighter action on `X` has an equivariant Borel map `π : X → Y` to an
aperiodic `ℤ`-space `(Y, φ)`, at least on the Borel set `S` with `π S ⊆ P`. Here
equivariant means `π (T x) = φ (π x)` and `π (a • x) = π x`.

Fix an interval exhaustion `F` of `φ` on `P`. For `x ∈ S`, the `F n`-class of `π x` is an
interval with `pos n x` points before `π x` and `len n x + 1` points in total. The *base point*
`base n x = T^{-pos} x` lies over the left end.

`x R_n y` iff `π x F_n π y` and `base n y = a • base n x` for some `a` supported in
`[-(len + n), n]`.

The `R_n` are finite Borel equivalence relations, they increase, and their union is the
orbit relation on `S`.
-/

open MeasureTheory

namespace Lamplighter

set_option linter.unusedSectionVars false

open Intervals

/-- The data for Step 2. -/
structure Setup (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] where
  L : LAction X 1
  φ : Equiv.Perm Y
  F : ℕ → Y → Y → Prop
  P : Set Y
  π : X → Y
  S : Set X

variable {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Y]

/-- The hypotheses of Step 2. -/
structure Setup.Good (U : Setup X Y) : Prop where
  D : Data U.φ U.F U.P
  πmeas : Measurable U.π
  πT : ∀ x, U.π (U.L.T x) = U.φ (U.π x)
  πact : ∀ a x, U.π (U.L.act a x) = U.π x
  Smeas : MeasurableSet U.S
  SP : ∀ x ∈ U.S, U.π x ∈ U.P

namespace Setup

variable (U : Setup X Y)

noncomputable def pos (n : ℕ) (x : X) : ℕ := off U.F U.φ n (U.π x)
noncomputable def len (n : ℕ) (x : X) : ℕ := off U.F U.φ n (U.π x) + fwd U.F U.φ n (U.π x)
noncomputable def base (n : ℕ) (x : X) : X := (U.L.T ^ (-(U.pos n x : ℤ))) x

/-- The approximating relations. -/
def Rel (n : ℕ) (x y : X) : Prop :=
  x = y ∨ (x ∈ U.S ∧ y ∈ U.S ∧ U.F n (U.π x) (U.π y) ∧
    ∃ a, InWin (-((U.len n x : ℤ) + n)) n a ∧ U.base n y = U.L.act a (U.base n x))

variable {U} (hU : U.Good)

include hU

lemma π_zpow (m : ℤ) : ∀ x, U.π ((U.L.T ^ m) x) = (U.φ ^ m) (U.π x) := by
  induction m using Int.induction_on with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hU.πT]
  | pred n ih =>
    intro x
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    congr 1
    apply U.φ.injective
    rw [← hU.πT]; simp

lemma len_eq {n : ℕ} {x y : X} (hx : x ∈ U.S) (h : U.F n (U.π x) (U.π y)) :
    U.len n y = U.len n x := hU.D.len_eq n (hU.SP x hx) h

lemma T_pos_base (n : ℕ) (x : X) : (U.L.T ^ (U.pos n x : ℤ)) (U.base n x) = x := by
  unfold base; rw [← U.L.Tpow_add]; simp

lemma rel_equiv (n : ℕ) : Equivalence (U.Rel n) := by
  refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
  · rintro x y (h | ⟨hx, hy, hF, a, ha, hb⟩)
    · exact Or.inl h.symm
    · refine Or.inr ⟨hy, hx, hU.D.symm hF, a, ?_, ?_⟩
      · rw [len_eq hU hx hF]; exact ha
      · rw [hb, U.L.act_self]
  · rintro x y z (rfl | ⟨hx, hy, hF, a, ha, hb⟩) (rfl | ⟨hy', hz, hF', b, hb', hc⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hy', hz, hF', b, hb', hc⟩
    · exact Or.inr ⟨hx, hy, hF, a, ha, hb⟩
    · refine Or.inr ⟨hx, hz, hU.D.trans hF hF', b + a, ?_, ?_⟩
      · rw [len_eq hU hx hF] at hb'; exact hb'.add ha
      · rw [hc, hb, U.L.act_add]

lemma measurableSet_pos (n p f : ℕ) :
    MeasurableSet {x | x ∈ U.S ∧ U.pos n x = p ∧ fwd U.F U.φ n (U.π x) = f} := by
  have : {x | x ∈ U.S ∧ U.pos n x = p ∧ fwd U.F U.φ n (U.π x) = f} =
      U.S ∩ U.π ⁻¹' (U.P ∩ {y | off U.F U.φ n y = p}) ∩
        U.π ⁻¹' (U.P ∩ {y | fwd U.F U.φ n y = f}) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, pos]
    constructor
    · rintro ⟨hx, h1, h2⟩; exact ⟨⟨hx, hU.SP x hx, h1⟩, hU.SP x hx, h2⟩
    · rintro ⟨⟨hx, -, h1⟩, -, h2⟩; exact ⟨hx, h1, h2⟩
  rw [this]
  exact (hU.Smeas.inter (hU.πmeas (hU.D.measurableSet_off_eq n p))).inter
    (hU.πmeas (hU.D.measurableSet_fwd_eq n f))

lemma measurableSet_pos' (n q : ℕ) : MeasurableSet {x | x ∈ U.S ∧ U.pos n x = q} := by
  have : {x | x ∈ U.S ∧ U.pos n x = q} =
      ⋃ f : ℕ, {x | x ∈ U.S ∧ U.pos n x = q ∧ fwd U.F U.φ n (U.π x) = f} := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    exact ⟨fun ⟨h1, h2⟩ => ⟨_, h1, h2, rfl⟩, fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩⟩
  rw [this]; exact MeasurableSet.iUnion fun f => measurableSet_pos hU n q f

lemma rel_meas (n : ℕ) : MeasurableSet (graph (U.Rel n)) := by
  have hG : MeasurableSet {z : X × X | U.F n (U.π z.1) (U.π z.2)} :=
    (hU.D.fber n).meas.preimage ((hU.πmeas.comp measurable_fst).prodMk
      (hU.πmeas.comp measurable_snd))
  have : graph (U.Rel n) = Set.diagonal X ∪
      ⋃ (p : ℕ) (f : ℕ) (q : ℕ) (a : Lamps)
        (_ : InWin (-(((p + f : ℕ) : ℤ) + n)) n a),
        ({x | x ∈ U.S ∧ U.pos n x = p ∧ fwd U.F U.φ n (U.π x) = f} ×ˢ
            {y | y ∈ U.S ∧ U.pos n y = q}) ∩
          {z : X × X | U.F n (U.π z.1) (U.π z.2)} ∩
          {z : X × X | (U.L.T ^ (-(q : ℤ))) z.2 = U.L.act a ((U.L.T ^ (-(p : ℤ))) z.1)} := by
    ext ⟨x, y⟩
    simp only [graph, Rel, Set.mem_setOf_eq, Set.mem_union, Set.mem_diagonal_iff,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, exists_prop]
    constructor
    · rintro (h | ⟨hx, hy, hF, a, ha, hb⟩)
      · exact Or.inl h
      · refine Or.inr ⟨U.pos n x, fwd U.F U.φ n (U.π x), U.pos n y, a, ?_, ?_⟩
        · simpa [len, pos] using ha
        · exact ⟨⟨⟨⟨hx, rfl, rfl⟩, hy, rfl⟩, hF⟩, hb⟩
    · rintro (h | ⟨p, f, q, a, ha, ⟨⟨⟨hx, rfl, rfl⟩, hy, rfl⟩, hF⟩, hb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hx, hy, hF, a, by simpa [len, pos] using ha, hb⟩
  rw [this]
  refine measurableSet_diagonal.union (MeasurableSet.iUnion fun p => MeasurableSet.iUnion
    fun f => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a =>
      MeasurableSet.iUnion fun _ => ?_)
  refine (((measurableSet_pos hU n p f).prod (measurableSet_pos' hU n q)).inter hG).inter ?_
  exact measurableSet_eq_fun ((U.L.meas_Tpow _).comp measurable_snd)
    ((U.L.meas_act a).comp ((U.L.meas_Tpow _).comp measurable_fst))

lemma rel_fin (n : ℕ) (x : X) : {y | U.Rel n x y}.Finite := by
  let W := {a : Lamps | InWin (-((U.len n x : ℤ) + n)) n a}
  have hW : W.Finite := finite_inWin _ _
  let g : ℕ × Lamps → X := fun p => (U.L.T ^ (p.1 : ℤ)) (U.L.act p.2 (U.base n x))
  apply (((Set.finite_Iic (U.len n x)).prod hW).image g).insert x |>.subset
  rintro y (h | ⟨hx, hy, hF, a, ha, hb⟩)
  · exact Or.inl h.symm
  · refine Or.inr ⟨(U.pos n y, a), ⟨?_, ha⟩, ?_⟩
    · change U.pos n y ≤ U.len n x
      rw [← len_eq hU hx hF]; unfold pos len; omega
    · simp only [g]; rw [← hb]; exact T_pos_base hU n y

lemma rel_isFBER (n : ℕ) : IsFBER (U.Rel n) :=
  ⟨rel_equiv hU n, rel_meas hU n, rel_fin hU n⟩

lemma orbit_of_F {n : ℕ} {x y : X} (h : U.F n (U.π x) (U.π y)) :
    ∃ m : ℤ, U.π y = (U.φ ^ m) (U.π x) := hU.D.orbit n _ _ h

lemma rel_mono (n : ℕ) (x y : X) (h : U.Rel n x y) : U.Rel (n + 1) x y := by
  rcases h with h | ⟨hx, hy, hF, a, ha, hb⟩
  · exact Or.inl h
  have hxP := hU.SP x hx
  obtain ⟨m, hm⟩ := orbit_of_F hU hF
  have hF1 : U.F (n + 1) (U.π x) (U.π y) := hU.D.mono _ _ _ hF
  have c0 := hU.D.coords_shift n hxP m (hm ▸ hF)
  have c1 := hU.D.coords_shift (n + 1) hxP m (hm ▸ hF1)
  rw [← hm] at c0 c1
  have mono := hU.D.coords_mono n hxP
  have e0 : (U.pos n y : ℤ) = U.pos n x + m := c0.1
  have e1 : (U.pos (n + 1) y : ℤ) = U.pos (n + 1) x + m := c1.1
  have l0 : U.len n x = U.pos n x + fwd U.F U.φ n (U.π x) := rfl
  have l1 : U.len (n + 1) x = U.pos (n + 1) x + fwd U.F U.φ (n + 1) (U.π x) := rfl
  have m0 : U.pos n x ≤ U.pos (n + 1) x := mono.1
  have m1 : fwd U.F U.φ n (U.π x) ≤ fwd U.F U.φ (n + 1) (U.π x) := mono.2
  have hbase : ∀ z, U.base (n + 1) z =
      (U.L.T ^ (-((U.pos (n + 1) z : ℤ) - U.pos n z))) (U.base n z) := by
    intro z
    unfold base; rw [← U.L.Tpow_add]; congr 2; ring
  have hd : (U.pos (n + 1) y : ℤ) - U.pos n y = (U.pos (n + 1) x : ℤ) - U.pos n x := by
    omega
  refine Or.inr ⟨hx, hy, hF1,
    shift (1 * -((U.pos (n + 1) x : ℤ) - U.pos n x)) a, ?_, ?_⟩
  · have hw := ha.shift (1 * -((U.pos (n + 1) x : ℤ) - U.pos n x))
    apply hw.mono
    · rw [l0] at *; rw [l1]; push_cast; omega
    · push_cast; omega
  · rw [hbase y, hbase x, hd, hb, U.L.Tpow_act]

lemma rel_sub_orb {n : ℕ} {x y : X} (h : U.Rel n x y) : restrictTo U.L.orb U.S x y := by
  rcases h with h | ⟨hx, hy, -, a, -, hb⟩
  · exact Or.inl h
  refine Or.inr ⟨hx, hy, shift (1 * (U.pos n y : ℤ)) a,
    (U.pos n y : ℤ) + -(U.pos n x : ℤ), ?_⟩
  conv_lhs => rw [← T_pos_base hU n y]
  rw [hb, U.L.Tpow_act]
  unfold base
  rw [← U.L.Tpow_add]

lemma orb_sub_rel {x y : X} (h : restrictTo U.L.orb U.S x y) : ∃ n, U.Rel n x y := by
  rcases h with h | ⟨hx, hy, a, m, rfl⟩
  · exact ⟨0, Or.inl h⟩
  have hxP := hU.SP x hx
  have hπy : U.π (U.L.act a ((U.L.T ^ m) x)) = (U.φ ^ m) (U.π x) := by
    rw [hU.πact, π_zpow hU]
  obtain ⟨n0, hn0⟩ := hU.D.exhaust _ hxP m
  obtain ⟨B, hB⟩ := exists_inWin a
  set n := max n0 B
  have hFn : U.F n (U.π x) ((U.φ ^ m) (U.π x)) := hU.D.mono_le (le_max_left _ _) hn0
  have c := hU.D.coords_shift n hxP m hFn
  rw [← hπy] at c hFn
  refine ⟨n, Or.inr ⟨hx, hy, hFn, shift (1 * -(U.pos n (U.L.act a ((U.L.T ^ m) x)) : ℤ)) a,
    ?_, ?_⟩⟩
  · have hw := hB.shift (1 * -(U.pos n (U.L.act a ((U.L.T ^ m) x)) : ℤ))
    apply hw.mono
    · simp only [len, pos] at *
      have : (B : ℤ) ≤ n := by exact_mod_cast le_max_right n0 B
      omega
    · have : (B : ℤ) ≤ n := by exact_mod_cast le_max_right n0 B
      omega
  · unfold base
    rw [U.L.Tpow_act, ← U.L.Tpow_add]
    congr 3
    simp only [pos] at *
    omega

/-- **Step 2.** -/
theorem step2 : HyperfiniteOn U.L.orb U.S :=
  ⟨U.Rel, rel_isFBER hU, rel_mono hU, fun _ _ =>
    ⟨orb_sub_rel hU, fun ⟨_, h⟩ => rel_sub_orb hU h⟩⟩

end Setup

end Lamplighter
