import Lamplighter.Decomp

/-!
# Identifying `A_I ⋊ ⟨t^k⟩` with `A ⋊ ⟨t^r⟩`, where `r = |I|`

Enumerate `I = {s 0, …, s (r-1)} ⊆ [0, k)` and set `e p = k * (p / r) + s (p % r)`.
Then `e` is a bijection from `ℤ` onto `{n | n % k ∈ I}`, and `e (p + r) = e p + k`.
So `ψ = mapDomain e` is an injective homomorphism onto `A_I` with `ψ ∘ shift r = shift k ∘ ψ`.
-/

namespace Lamplighter

open Finsupp

section

variable (k : ℤ) (I : Finset ℤ) (hr : 0 < I.card)

/-- The residue index `p % r`, as an element of `Fin r`. -/
def idx (p : ℤ) : Fin I.card :=
  ⟨(p % (I.card : ℤ)).toNat, by
    have := Int.emod_lt_of_pos p (by exact_mod_cast hr : (0 : ℤ) < I.card); omega⟩

/-- The enumeration of `I`. -/
noncomputable def sI (l : Fin I.card) : ℤ := (I.equivFin.symm l : ℤ)

/-- The remapping of positions. -/
noncomputable def eMap (p : ℤ) : ℤ := k * (p / I.card) + sI I (idx I hr p)

end

variable {k : ℤ} (hk : 0 < k) {I : Finset ℤ} (hI : ∀ i ∈ I, 0 ≤ i ∧ i < k) (hr : 0 < I.card)

include hk hI in
lemma sI_bounds (l : Fin I.card) : 0 ≤ sI I l ∧ sI I l < k := hI _ (I.equivFin.symm l).2

lemma sI_inj {l l' : Fin I.card} (h : sI I l = sI I l') : l = l' :=
  I.equivFin.symm.injective (Subtype.ext h)

lemma idx_val (p : ℤ) : ((idx I hr p : ℕ) : ℤ) = p % I.card := by
  have := Int.emod_nonneg p (by exact_mod_cast hr.ne' : (I.card : ℤ) ≠ 0)
  simp [idx]; omega

lemma idx_add (p : ℤ) : idx I hr (p + I.card) = idx I hr p := by
  apply Fin.ext; simp [idx]

include hk hI in
lemma eMap_emod (p : ℤ) : eMap k I hr p % k = sI I (idx I hr p) := by
  have := sI_bounds hk hI (idx I hr p)
  rw [eMap, Int.add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt this.1 this.2]

include hk hI in
lemma eMap_ediv (p : ℤ) : eMap k I hr p / k = p / I.card := by
  have := sI_bounds hk hI (idx I hr p)
  rw [eMap, Int.add_comm, Int.add_mul_ediv_left _ _ hk.ne', Int.ediv_eq_zero_of_lt this.1 this.2,
    zero_add]

lemma eMap_add (p : ℤ) : eMap k I hr (p + I.card) = eMap k I hr p + k := by
  have hc : (0 : ℤ) < I.card := by exact_mod_cast hr
  have : (p + I.card) / (I.card : ℤ) = p / I.card + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hc.ne']
  rw [eMap, eMap, idx_add, this]; ring

include hk hI in
lemma eMap_injective : Function.Injective (eMap k I hr) := by
  intro p q h
  have h1 := eMap_emod hk hI hr p
  have h2 := eMap_emod hk hI hr q
  have h3 := eMap_ediv hk hI hr p
  have h4 := eMap_ediv hk hI hr q
  rw [h] at h1 h3
  have hl : idx I hr p = idx I hr q := sI_inj (h1.symm.trans h2)
  have hm : p % I.card = q % I.card := by rw [← idx_val hr, ← idx_val hr, hl]
  have hd : p / I.card = q / I.card := h3.symm.trans h4
  rw [← Int.emod_add_ediv p I.card, ← Int.emod_add_ediv q I.card, hm, hd]

include hk hI in
lemma eMap_mem (p : ℤ) : eMap k I hr p % k ∈ I := by
  rw [eMap_emod hk hI hr]; exact (I.equivFin.symm _).2

include hk in
lemma eMap_surj {n : ℤ} (h : n % k ∈ I) : ∃ p, eMap k I hr p = n := by
  have hc : (0 : ℤ) < I.card := by exact_mod_cast hr
  set l := I.equivFin ⟨n % k, h⟩
  refine ⟨(l : ℕ) + I.card * (n / k), ?_⟩
  have hl : ((l : ℕ) : ℤ) < I.card := by exact_mod_cast l.2
  have hl0 : (0 : ℤ) ≤ (l : ℕ) := by positivity
  have hidx : idx I hr ((l : ℕ) + I.card * (n / k)) = l := by
    apply Fin.ext
    have := idx_val hr ((l : ℕ) + I.card * (n / k))
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hl0 hl] at this
    exact_mod_cast this
  have hdiv : (((l : ℕ) : ℤ) + I.card * (n / k)) / I.card = n / k := by
    rw [Int.add_mul_ediv_left _ _ hc.ne', Int.ediv_eq_zero_of_lt hl0 hl, zero_add]
  rw [eMap, hidx, hdiv, sI]
  simp only [l, Equiv.symm_apply_apply]
  have := Int.emod_add_ediv n k
  linarith

/-- The embedding `A → A_I`. -/
noncomputable def psi : Lamps →+ Lamps := Finsupp.mapDomain.addMonoidHom (eMap k I hr)

lemma shift_eq_mapDomain (d : ℤ) (a : Lamps) : shift d a = Finsupp.mapDomain (· + d) a := by
  rw [shift, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]; rfl

lemma psi_shift (a : Lamps) : psi (k := k) hr (shift I.card a) = shift k (psi (k := k) hr a) := by
  change Finsupp.mapDomain (eMap k I hr) (shift I.card a) =
    shift k (Finsupp.mapDomain (eMap k I hr) a)
  rw [shift_eq_mapDomain, shift_eq_mapDomain, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext p
  exact eMap_add hr p

include hk hI in
lemma psi_injective : Function.Injective (psi (k := k) hr) :=
  Finsupp.mapDomain_injective (eMap_injective hk hI hr)

include hk hI in
lemma psi_mem (a : Lamps) : psi (k := k) hr a ∈ AI k I := by
  intro n hn
  by_contra h
  apply hn
  apply Finsupp.mapDomain_notin_range
  rintro ⟨p, rfl⟩
  exact h (eMap_mem hk hI hr p)

include hk hI in
lemma psi_surj {c : Lamps} (hc : c ∈ AI k I) : ∃ a, psi (k := k) hr a = c := by
  refine ⟨Finsupp.comapDomain _ c (eMap_injective hk hI hr).injOn, ?_⟩
  exact Finsupp.mapDomain_comapDomain (eMap k I hr) (eMap_injective hk hI hr) c fun n hn =>
    eMap_surj hk hr (hc n (Finsupp.mem_support_iff.mp hn))

end Lamplighter
