import Lamplighter.Transfer

/-!
# Inducing from `Γ_r = A ⋊ ⟨t^r⟩` up to `Γ = A ⋊ ⟨t⟩`

A free Borel action of `Γ_r` on `Z` induces a free Borel action of `Γ` on `Z × Fin r`. The
point `(z, i)` stands for `t^i z`. So the CJMST free theorem for `Γ` gives hyperfiniteness of
free `Γ_r`-actions.
-/

open MeasureTheory

namespace Lamplighter

set_option linter.unusedSectionVars false

/-- **Conley–Jackson–Marks–Seward–Tucker-Drob** (arXiv:2009.06721, Cor. 7.4 together with
Thm. 6.4): every free Borel action of the lamplighter group `ℤ₂ ≀ ℤ` on a standard Borel space
has hyperfinite orbit equivalence relation. -/
def CJMST_Statement : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (L : LAction Z 1),
    (∀ z (a : Lamps) (m : ℤ), L.act a ((L.T ^ m) z) = z → a = 0 ∧ m = 0) → Hyperfinite L.orb

lemma ediv_emod_succ (a r : ℤ) (hr : 0 < r) :
    (a % r + 1 < r ∧ (a + 1) % r = a % r + 1 ∧ (a + 1) / r = a / r) ∨
      (a % r = r - 1 ∧ (a + 1) % r = 0 ∧ (a + 1) / r = a / r + 1) := by
  have h1 := Int.emod_add_ediv a r
  have b1 := Int.emod_nonneg a hr.ne'
  have b2 := Int.emod_lt_of_pos a hr
  by_cases h : a % r + 1 < r
  · left
    have := (Int.ediv_emod_unique (a := a + 1) (b := r) (q := a / r) (r := a % r + 1) hr).2
      ⟨by linarith, by omega, h⟩
    exact ⟨h, this.2, this.1⟩
  · right
    have hr1 : a % r = r - 1 := by omega
    have := (Int.ediv_emod_unique (a := a + 1) (b := r) (q := a / r + 1) (r := 0) hr).2
      ⟨by rw [mul_add]; linarith, le_refl _, hr⟩
    exact ⟨hr1, this.2, this.1⟩

lemma ediv_emod_pred (a r : ℤ) (hr : 0 < r) :
    (0 < a % r ∧ (a - 1) % r = a % r - 1 ∧ (a - 1) / r = a / r) ∨
      (a % r = 0 ∧ (a - 1) % r = r - 1 ∧ (a - 1) / r = a / r - 1) := by
  have h1 := Int.emod_add_ediv a r
  have b1 := Int.emod_nonneg a hr.ne'
  have b2 := Int.emod_lt_of_pos a hr
  by_cases h : 0 < a % r
  · left
    have := (Int.ediv_emod_unique (a := a - 1) (b := r) (q := a / r) (r := a % r - 1) hr).2
      ⟨by linarith, by omega, by omega⟩
    exact ⟨h, this.2, this.1⟩
  · right
    have h0 : a % r = 0 := by omega
    have := (Int.ediv_emod_unique (a := a - 1) (b := r) (q := a / r - 1) (r := r - 1) hr).2
      ⟨by rw [mul_sub]; linarith, by omega, by omega⟩
    exact ⟨h0, this.2, this.1⟩

lemma perm_zpow_succ' {α : Type*} (f : Equiv.Perm α) (q : ℤ) (x : α) :
    (f ^ (q + 1)) x = f ((f ^ q) x) := by
  rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]

lemma perm_zpow_pred' {α : Type*} (f : Equiv.Perm α) (q : ℤ) (x : α) :
    (f ^ (q - 1)) x = f⁻¹ ((f ^ q) x) := by
  rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]

namespace Induce

variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {r : ℕ}

/-- The forward map `t` on `Z × Fin r`. -/
def fwdMap (hr : 0 < r) (L : LAction Z r) (p : Z × Fin r) : Z × Fin r :=
  if h : p.2.val + 1 < r then (p.1, ⟨p.2.val + 1, h⟩) else (L.T p.1, ⟨0, hr⟩)

/-- Its inverse. -/
def bwdMap (hr : 0 < r) (L : LAction Z r) (p : Z × Fin r) : Z × Fin r :=
  if h : p.2.val = 0 then (L.T.symm p.1, ⟨r - 1, by omega⟩) else (p.1, ⟨p.2.val - 1, by omega⟩)

/-- `t` acting on `Z × Fin r`. -/
def Tind (hr : 0 < r) (L : LAction Z r) : Equiv.Perm (Z × Fin r) where
  toFun := fwdMap hr L
  invFun := bwdMap hr L
  left_inv := by
    rintro ⟨z, i⟩
    unfold fwdMap bwdMap
    by_cases h : i.val + 1 < r
    · simp only [h, dite_true]
      have : ¬ (i.val + 1 = 0) := by omega
      simp only [this, dite_false]
      ext <;> simp
    · simp only [h, dite_false, dite_true]
      ext
      · simp
      · simp; omega
  right_inv := by
    rintro ⟨z, i⟩
    unfold fwdMap bwdMap
    by_cases h : i.val = 0
    · simp only [h, dite_true]
      have : ¬ (r - 1 + 1 < r) := by omega
      simp only [this, dite_false]
      ext
      · simp
      · simp; omega
    · simp only [h, dite_false]
      have : i.val - 1 + 1 < r := by omega
      simp only [this, dite_true]
      ext
      · simp
      · simp; omega

/-- The induced action. -/
noncomputable def act (L : LAction Z r) (a : Lamps) (p : Z × Fin r) : Z × Fin r :=
  (L.act (shift (-(p.2.val : ℤ)) a) p.1, p.2)

lemma measurable_sections {f : Z × Fin r → Z × Fin r}
    (h : ∀ i : Fin r, Measurable fun z => f (z, i)) : Measurable f :=
  measurable_from_prod_countable_left h

/-- The induced `LAction`. -/
noncomputable def ind (hr : 0 < r) (L : LAction Z r) : LAction (Z × Fin r) 1 where
  act := act L
  act_zero p := by simp [act, L.act_zero]
  act_add a b p := by simp [act, L.act_add]
  T := Tind hr L
  meas_act a := measurable_sections fun i => by
    change Measurable fun z => (L.act (shift (-(i.val : ℤ)) a) z, i)
    exact (L.meas_act _).prodMk measurable_const
  meas_T := measurable_sections fun i => by
    change Measurable fun z => fwdMap hr L (z, i)
    unfold fwdMap
    by_cases h : i.val + 1 < r
    · simp only [h, dite_true]
      convert measurable_prodMk_right (β := Fin r) (y := (⟨i.val + 1, h⟩ : Fin r)) using 1
    · simp only [h, dite_false]; exact measurable_prodMk_right.comp L.meas_T
  meas_Tsymm := measurable_sections fun i => by
    change Measurable fun z => bwdMap hr L (z, i)
    unfold bwdMap
    by_cases h : i.val = 0
    · simp only [h, dite_true]
      convert (measurable_prodMk_right (β := Fin r) (y := (⟨r - 1, by omega⟩ : Fin r))).comp
        L.meas_Tsymm using 1
    · simp only [h, dite_false]
      convert measurable_prodMk_right (β := Fin r) (y := (⟨i.val - 1, by omega⟩ : Fin r)) using 1
  comm a p := by
    obtain ⟨z, i⟩ := p
    change fwdMap hr L (act L a (z, i)) = act L (shift 1 a) (fwdMap hr L (z, i))
    unfold fwdMap act
    by_cases h : i.val + 1 < r
    · simp only [h, dite_true]
      refine Prod.ext ?_ rfl
      simp only [shift_shift]
      congr 1
      exact congrArg (fun d => shift d a) (by push_cast; ring)
    · simp only [h, dite_false]
      have hi : (i.val : ℤ) = r - 1 := by omega
      refine Prod.ext ?_ rfl
      simp only [L.comm, shift_shift]
      congr 1
      exact congrArg (fun d => shift d a) (by push_cast; rw [hi]; ring)

lemma Tpow_formula (hr : 0 < r) (L : LAction Z r) (m : ℤ) : ∀ (z : Z) (i : Fin r),
    (((ind hr L).T ^ m) (z, i)).1 = (L.T ^ (((i : ℤ) + m) / r)) z ∧
      ((((ind hr L).T ^ m) (z, i)).2 : ℤ) = ((i : ℤ) + m) % r := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  induction m using Int.induction_on with
  | zero =>
    intro z i
    have h0 : (i : ℤ) / r = 0 := Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast i.2)
    have h1 : (i : ℤ) % r = i := Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.2)
    simp [h0, h1]
  | succ n ih =>
    intro z i
    obtain ⟨ih1, ih2⟩ := ih z i
    rw [show (n : ℤ) + 1 = 1 + n by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    set p := ((ind hr L).T ^ (n : ℤ)) (z, i) with hp
    change (fwdMap hr L p).1 = _ ∧ ((fwdMap hr L p).2 : ℤ) = _
    unfold fwdMap
    rw [show (i : ℤ) + (1 + n) = ((i : ℤ) + n) + 1 by ring]
    rcases ediv_emod_succ ((i : ℤ) + n) r hr' with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
    · have h : p.2.val + 1 < r := by omega
      simp only [h, dite_true]
      exact ⟨by rw [ih1, e2], by push_cast; rw [e1, ih2]⟩
    · have h : ¬ (p.2.val + 1 < r) := by omega
      simp only [h, dite_false]
      refine ⟨?_, by rw [e1]; simp⟩
      rw [ih1, e2, perm_zpow_succ']
  | pred n ih =>
    intro z i
    obtain ⟨ih1, ih2⟩ := ih z i
    rw [show -(n : ℤ) - 1 = -1 + -n by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    set p := ((ind hr L).T ^ (-(n : ℤ))) (z, i) with hp
    change (bwdMap hr L p).1 = _ ∧ ((bwdMap hr L p).2 : ℤ) = _
    unfold bwdMap
    rw [show (i : ℤ) + (-1 + -n) = ((i : ℤ) + -n) - 1 by ring]
    rcases ediv_emod_pred ((i : ℤ) + -n) r hr' with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
    · have h : ¬ p.2.val = 0 := by omega
      simp only [h, dite_false]
      refine ⟨by rw [ih1, e2], ?_⟩
      have : 1 ≤ p.2.val := by omega
      push_cast [this]; rw [e1, ih2]
    · have h : p.2.val = 0 := by omega
      simp only [h, dite_true]
      refine ⟨?_, by rw [e1]; push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring⟩
      rw [ih1, e2, perm_zpow_pred']
      rfl

lemma ind_free (hr : 0 < r) (L : LAction Z r) (hfree : ∀ z (a : Lamps) (q : ℤ), L.act a ((L.T ^ q) z) = z → a = 0 ∧ q = 0) :
    ∀ p (a : Lamps) (m : ℤ), (ind hr L).act a (((ind hr L).T ^ m) p) = p → a = 0 ∧ m = 0 := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  rintro ⟨z, i⟩ a m h
  obtain ⟨f1, f2⟩ := Tpow_formula hr L m z i
  set p := ((ind hr L).T ^ m) (z, i)
  have h1 : L.act (shift (-(p.2.val : ℤ)) a) p.1 = z := congrArg Prod.fst h
  have h2 : p.2 = i := congrArg Prod.snd h
  have hmod : ((i : ℤ) + m) % r = i := by rw [← f2, h2]
  have hdiv := Int.emod_add_ediv ((i : ℤ) + m) r
  rw [f1] at h1
  obtain ⟨ha, hq⟩ := hfree z _ _ h1
  have hm : m = r * (((i : ℤ) + m) / r) := by linarith
  refine ⟨?_, by rw [hm, hq, mul_zero]⟩
  have := congrArg (shift ((p.2.val : ℤ))) ha
  simpa using this

lemma ind_orb (hr : 0 < r) (L : LAction Z r) (z z' : Z) :
    (ind hr L).orb (z, ⟨0, hr⟩) (z', ⟨0, hr⟩) ↔ L.orb z z' := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  constructor
  · rintro ⟨a, m, h⟩
    obtain ⟨f1, f2⟩ := Tpow_formula hr L m z ⟨0, hr⟩
    set p := ((ind hr L).T ^ m) (z, ⟨0, hr⟩)
    have h1 : z' = L.act (shift (-(p.2.val : ℤ)) a) p.1 := congrArg Prod.fst h
    have h2 : (0 : ℕ) = p.2.val := congrArg (fun q : Z × Fin r => q.2.val) h
    rw [← h2, f1] at h1
    exact ⟨_, _, by simpa using h1⟩
  · rintro ⟨a, q, rfl⟩
    refine ⟨a, r * q, ?_⟩
    obtain ⟨f1, f2⟩ := Tpow_formula hr L (r * q) z ⟨0, hr⟩
    simp only [Fin.val_mk, Nat.cast_zero, zero_add] at f1 f2
    rw [Int.mul_ediv_cancel_left _ hr'.ne'] at f1
    rw [Int.mul_emod_right] at f2
    apply Prod.ext
    · change _ = L.act (shift (-(((((ind hr L).T ^ (r * q)) (z, ⟨0, hr⟩)).2.val : ℕ) : ℤ)) a) _
      rw [f1]
      have : ((((ind hr L).T ^ ((r : ℤ) * q)) (z, ⟨0, hr⟩)).2.val : ℤ) = 0 := f2
      rw [this]; simp
    · change (⟨0, hr⟩ : Fin r) = (((ind hr L).T ^ ((r : ℤ) * q)) (z, ⟨0, hr⟩)).2
      ext; simp only [Fin.val_mk]; omega

/-- Free Borel actions of `Γ_r` (`r ≥ 1`) are hyperfinite, given CJMST. -/
theorem hyperfinite_free (hr : 0 < r) (L : LAction Z r) (hC : CJMST_Statement)
    (hfree : ∀ z (a : Lamps) (q : ℤ), L.act a ((L.T ^ q) z) = z → a = 0 ∧ q = 0) :
    Hyperfinite L.orb := by
  have h := hC (Z × Fin r) (ind hr L) (ind_free hr L hfree)
  refine hyperfinite_pullback (fun z => (z, (⟨0, hr⟩ : Fin r))) (measurable_id.prodMk
    measurable_const) (fun z z' h => congrArg Prod.fst h) (fun z z' => ?_) h
  exact (ind_orb hr L z z').symm

end Induce

end Lamplighter
