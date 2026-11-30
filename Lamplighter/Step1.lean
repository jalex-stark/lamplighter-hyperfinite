import Lamplighter.Framework

/-!
# Orbit relations, the lamp subgroup, and Step 1

Step 1: on the invariant set where some stabilizer element moves the lamplighter,
every orbit is a finite union of `A`-orbits. So JKL applies.
-/

open MeasureTheory

namespace Lamplighter

set_option linter.unusedSectionVars false

namespace LAction

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {k : ℤ} (L : LAction X k)

lemma measurableSet_fix (a : Lamps) (m : ℤ) : MeasurableSet {x | L.act a ((L.T ^ m) x) = x} :=
  measurableSet_eq_fun ((L.meas_act a).comp (L.meas_Tpow m)) measurable_id

lemma orb_isCBER : IsCBER L.orb where
  equiv := L.orb_equiv
  meas := by
    have : graph L.orb = ⋃ a : Lamps, ⋃ m : ℤ, {p : X × X | p.2 = L.act a ((L.T ^ m) p.1)} := by
      ext ⟨x, y⟩; simp [graph, orb]
    rw [this]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun m =>
      measurableSet_eq_fun measurable_snd
        (((L.meas_act a).comp (L.meas_Tpow m)).comp measurable_fst)
  count x := by
    have : {y | L.orb x y} = Set.range (fun p : Lamps × ℤ => L.act p.1 ((L.T ^ p.2) x)) := by
      ext y; simp [orb, eq_comm]
    rw [this]; exact Set.countable_range _

lemma orbA_isCBER : IsCBER L.orbA where
  equiv := ⟨fun x => ⟨0, (L.act_zero x).symm⟩,
    fun {x y} ⟨a, h⟩ => ⟨a, by rw [h, L.act_self]⟩,
    fun {x y z} ⟨a, h1⟩ ⟨b, h2⟩ => ⟨b + a, by rw [h2, h1, L.act_add]⟩⟩
  meas := by
    have : graph L.orbA = ⋃ a : Lamps, {p : X × X | p.2 = L.act a p.1} := by
      ext ⟨x, y⟩; simp [graph, orbA]
    rw [this]
    exact MeasurableSet.iUnion fun a =>
      measurableSet_eq_fun measurable_snd ((L.meas_act a).comp measurable_fst)
  count x := by
    have : {y | L.orbA x y} = Set.range (fun a : Lamps => L.act a x) := by
      ext y; simp [orbA, eq_comm]
    rw [this]; exact Set.countable_range _

/-- The window approximations of the `A`-orbit relation. -/
def orbAWin (n : ℕ) (x y : X) : Prop := ∃ a, InWin (-(n : ℤ)) n a ∧ y = L.act a x

lemma inWin_zero (l u : ℤ) : InWin l u 0 := fun i hi => (hi (by simp)).elim

lemma orbAWin_isFBER (n : ℕ) : IsFBER (L.orbAWin n) where
  equiv := ⟨fun x => ⟨0, inWin_zero _ _, (L.act_zero x).symm⟩,
    fun {x y} ⟨a, ha, h⟩ => ⟨a, ha, by rw [h, L.act_self]⟩,
    fun {x y z} ⟨a, ha, h1⟩ ⟨b, hb, h2⟩ => ⟨b + a, hb.add ha, by rw [h2, h1, L.act_add]⟩⟩
  meas := by
    have : graph (L.orbAWin n) =
        ⋃ a : Lamps, ⋃ (_ : InWin (-(n : ℤ)) n a), {p : X × X | p.2 = L.act a p.1} := by
      ext ⟨x, y⟩; simp [graph, orbAWin]
    rw [this]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ =>
      measurableSet_eq_fun measurable_snd ((L.meas_act a).comp measurable_fst)
  fin x := by
    apply ((finite_inWin (-(n : ℤ)) n).image (fun a => L.act a x)).subset
    rintro y ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩

lemma hyperfinite_orbA : Hyperfinite L.orbA := by
  refine ⟨L.orbAWin, L.orbAWin_isFBER, ?_, ?_⟩
  · rintro n x y ⟨a, ha, h⟩
    exact ⟨a, ha.mono (by push_cast; linarith) (by push_cast; linarith), h⟩
  · intro x y
    constructor
    · rintro ⟨a, h⟩
      obtain ⟨B, hB⟩ := exists_inWin a
      exact ⟨B, a, hB, h⟩
    · rintro ⟨n, a, -, h⟩
      exact ⟨a, h⟩

/-- If `T^p x ∈ A·x` then `T^(p q) x ∈ A·x` for all `q`. -/
lemma Tpow_mul_mem (x : X) (p : ℤ) (b : Lamps) (hb : (L.T ^ p) x = L.act b x) :
    ∀ q : ℤ, ∃ c, (L.T ^ (p * q)) x = L.act c x := by
  intro q
  induction q using Int.induction_on with
  | zero => exact ⟨0, by simp [L.act_zero]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨shift (k * p) c + b, ?_⟩
    rw [show p * ((n : ℤ) + 1) = p + p * n by ring, L.Tpow_add, hc, L.Tpow_act, hb, L.act_add]
  | pred n ih =>
    obtain ⟨c, hc⟩ := ih
    -- `T^{-p} x = act (shift (-k p) b) x`
    have hneg : (L.T ^ (-p)) x = L.act (shift (k * -p) b) x := by
      have h1 : x = (L.T ^ (-p)) ((L.T ^ p) x) := by rw [← L.Tpow_add]; simp
      rw [hb, L.Tpow_act] at h1
      calc (L.T ^ (-p)) x
          = L.act (shift (k * -p) b) (L.act (shift (k * -p) b) ((L.T ^ (-p)) x)) := by
            rw [L.act_self]
        _ = L.act (shift (k * -p) b) x := by rw [← h1]
    refine ⟨shift (k * -p) c + shift (k * -p) b, ?_⟩
    rw [show p * (-(n : ℤ) - 1) = -p + p * -n by ring, L.Tpow_add, hc, L.Tpow_act, hneg,
      L.act_add]

end LAction

/-- **Step 1.** -/
theorem step1 (hJKL : JKL_Statement) {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {k : ℤ} (L : LAction X k) (S : Set X) (hS : MeasurableSet S)
    (hinv : ∀ x y, L.orb x y → (x ∈ S ↔ y ∈ S))
    (hfix : ∀ x ∈ S, ∃ (a : Lamps) (m : ℤ), m ≠ 0 ∧ L.act a ((L.T ^ m) x) = x) :
    HyperfiniteOn L.orb S := by
  classical
  apply hJKL X (restrictTo L.orb S) (restrictTo L.orbA S) (L.orb_isCBER.restrict hS)
    (L.orbA_isCBER.restrict hS)
  · rintro x y (h | ⟨hx, hy, a, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx, hy, a, 0, by simpa using h⟩
  · exact L.hyperfinite_orbA.restrict hS
  · intro x
    by_cases hx : x ∈ S
    · obtain ⟨a, m, hm, hfx⟩ := hfix x hx
      -- get `p > 0` and `b` with `T^p x = b • x`
      have key : ∃ p : ℕ, 0 < p ∧ ∃ b, (L.T ^ (p : ℤ)) x = L.act b x := by
        have hTm : (L.T ^ m) x = L.act a x := by
          have := congrArg (L.act a) hfx
          rwa [L.act_self] at this
        rcases lt_or_gt_of_ne hm with hlt | hgt
        · refine ⟨(-m).toNat, by omega, shift (k * -m) a, ?_⟩
          rw [show (((-m).toNat : ℕ) : ℤ) = -m by omega]
          have h1 : x = (L.T ^ (-m)) ((L.T ^ m) x) := by rw [← L.Tpow_add]; simp
          rw [hTm, L.Tpow_act] at h1
          calc (L.T ^ (-m)) x
              = L.act (shift (k * -m) a) (L.act (shift (k * -m) a) ((L.T ^ (-m)) x)) := by
                rw [L.act_self]
            _ = L.act (shift (k * -m) a) x := by rw [← h1]
        · exact ⟨m.toNat, by omega, a, by rw [show ((m.toNat : ℕ) : ℤ) = m by omega]; exact hTm⟩
      obtain ⟨p, hp, b, hb⟩ := key
      refine ⟨(Finset.range p).image (fun j : ℕ => (L.T ^ (j : ℤ)) x), ?_⟩
      rintro y (h | ⟨-, hy, a', m', rfl⟩)
      · exact ⟨x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, by simp⟩, Or.inl h⟩
      · set q := m' / (p : ℤ)
        set j := m' % (p : ℤ)
        have hj0 : 0 ≤ j := Int.emod_nonneg _ (by omega)
        have hjp : j < p := Int.emod_lt_of_pos _ (by omega)
        obtain ⟨c, hc⟩ := L.Tpow_mul_mem x p b hb q
        have hm' : m' = j + p * q := by have := Int.emod_add_ediv m' p; linarith
        refine ⟨(L.T ^ (j.toNat : ℤ)) x,
          Finset.mem_image.mpr ⟨j.toNat, Finset.mem_range.mpr (by omega), rfl⟩, Or.inr ⟨?_, hy, ?_⟩⟩
        · exact (hinv x _ ⟨0, j.toNat, by simp [L.act_zero]⟩).1 hx
        · refine ⟨a' + shift (k * j) c, ?_⟩
          rw [show ((j.toNat : ℕ) : ℤ) = j by omega, hm', L.Tpow_add, hc, L.Tpow_act, L.act_add]
    · refine ⟨{x}, ?_⟩
      rintro y (h | ⟨hx', -, -⟩)
      · exact ⟨x, Finset.mem_singleton_self _, Or.inl h⟩
      · exact absurd hx' hx

end Lamplighter
