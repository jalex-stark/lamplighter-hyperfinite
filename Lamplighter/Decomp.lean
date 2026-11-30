import Lamplighter.Basic

/-!
# The finite-index decomposition

Let `B ≤ A` be invariant under shifts by multiples of `k`. Let `I ⊆ [0, k)` be a set of
residues such that, for every residue `j ∉ I`, some element of `B` lives on residues `I ∪ {j}`
and actually uses residue `j`. Then every `a ∈ A` decomposes as

  `a = f + c + b`,

where `f` is supported in a fixed finite window `[0, TOP]`, `c` uses only residues in `I`, and
`b ∈ B`. So `A = (finite set) + A_I + B`.

The proof is elementary: no structure theory of modules is needed.
-/

namespace Lamplighter

open Finsupp

/-- Elements supported in `s`. -/
def supp (s : Set ℤ) : AddSubgroup Lamps where
  carrier := {a | ∀ n, a n ≠ 0 → n ∈ s}
  zero_mem' := by intro n h; simp at h
  add_mem' := by
    intro a b ha hb n h
    simp only [Finsupp.add_apply] at h
    by_cases h1 : a n = 0
    · exact hb n (by simpa [h1] using h)
    · exact ha n h1
  neg_mem' := by
    intro a ha n h
    exact ha n (by simpa using h)

lemma mem_supp {s : Set ℤ} {a : Lamps} : a ∈ supp s ↔ ∀ n, a n ≠ 0 → n ∈ s := Iff.rfl

/-- Elements using only residues (mod `k`) in `I`. -/
def AI (k : ℤ) (I : Finset ℤ) : AddSubgroup Lamps := supp {n | n % k ∈ I}

lemma zmod2_eq_one {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

lemma lamps_add_self (a : Lamps) : a + a = 0 := by
  ext i; simp [CharTwo.add_self_eq_zero]

lemma mem_of_singles (H : AddSubgroup Lamps) (u : Lamps)
    (h : ∀ n, u n ≠ 0 → Finsupp.single n (1 : ZMod 2) ∈ H) : u ∈ H := by
  rw [← Finsupp.sum_single u]
  unfold Finsupp.sum
  apply AddSubgroup.sum_mem
  intro n hn
  have hn' := Finsupp.mem_support_iff.mp hn
  rw [zmod2_eq_one hn']
  exact h n hn'

lemma no_between {k : ℤ} (hk : 0 < k) {a b : ℤ} (h : a % k = b % k) (h1 : b < a)
    (h2 : a < b + k) : False := by
  have ha := Int.emod_add_ediv a k
  have hb := Int.emod_add_ediv b k
  have : k * (a / k - b / k) = a - b := by rw [mul_sub]; linarith
  rcases le_or_gt (a / k - b / k) 0 with hq | hq
  · nlinarith
  · nlinarith

lemma shift_mul_emod {k : ℤ} (m n : ℤ) : (n - k * m) % k = n % k := by
  rw [sub_eq_add_neg, show -(k * m) = k * (-m) by ring, Int.add_mul_emod_self_left]

/-- Normalize a witness so that its residue-`j` part starts exactly at `j`. -/
lemma normalize {k : ℤ} (hk : 0 < k) (B : AddSubgroup Lamps)
    (hB : ∀ (m : ℤ) b, b ∈ B → shift (k * m) b ∈ B) (I : Finset ℤ) {j : ℤ} (hj0 : 0 ≤ j)
    (hjk : j < k) {b : Lamps} (hb : b ∈ B) (hbI : b ∈ AI k (insert j I))
    (hbn : ∃ n, b n ≠ 0 ∧ n % k = j) :
    ∃ b' ∈ B, ∃ top : ℤ, b' ∈ AI k (insert j I) ∧ b' j ≠ 0 ∧ b' top ≠ 0 ∧ top % k = j ∧
      j ≤ top ∧ ∀ n, b' n ≠ 0 → n % k = j → j ≤ n ∧ n ≤ top := by
  classical
  let Js := b.support.filter (fun n => n % k = j)
  have hne : Js.Nonempty := by
    obtain ⟨n, h1, h2⟩ := hbn
    exact ⟨n, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h1, h2⟩⟩
  set lo := Js.min' hne
  set hi := Js.max' hne
  have hlo : lo ∈ Js := Js.min'_mem hne
  have hhi : hi ∈ Js := Js.max'_mem hne
  have hlo' := Finset.mem_filter.mp hlo
  have hhi' := Finset.mem_filter.mp hhi
  have hjj : j % k = j := Int.emod_eq_of_lt hj0 hjk
  -- `j - lo` is a multiple of `k`
  have hdvd : (j - lo) % k = 0 := by
    rw [Int.sub_emod, hjj, hlo'.2]; simp
  set m := (j - lo) / k
  have hm : j - lo = k * m := by have := Int.emod_add_ediv (j - lo) k; rw [hdvd] at this; linarith
  have hsh : ∀ n, shift (k * m) b n = b (n - k * m) := fun n => shift_apply _ _ _
  have hlohi : lo ≤ hi := Js.min'_le hi hhi
  refine ⟨shift (k * m) b, hB m b hb, hi + k * m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [hsh] at hn
    have : (n - k * m) % k ∈ insert j I := hbI (n - k * m) hn
    rwa [shift_mul_emod] at this
  · rw [hsh, show j - k * m = lo by linarith]
    exact Finsupp.mem_support_iff.mp hlo'.1
  · rw [hsh, show hi + k * m - k * m = hi by ring]
    exact Finsupp.mem_support_iff.mp hhi'.1
  · rw [Int.add_mul_emod_self_left]; exact hhi'.2
  · linarith
  · intro n hn hnk
    rw [hsh] at hn
    have hmem : n - k * m ∈ Js := Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr hn, by rw [shift_mul_emod]; exact hnk⟩
    have h1 := Js.min'_le _ hmem
    have h2 := Js.le_max' _ hmem
    constructor <;> linarith

/-- **The decomposition.** -/
theorem decomp {k : ℤ} (hk : 0 < k) (B : AddSubgroup Lamps)
    (hB : ∀ (m : ℤ) b, b ∈ B → shift (k * m) b ∈ B) (I : Finset ℤ)
    (hmax : ∀ j, 0 ≤ j → j < k → j ∉ I →
      ∃ b ∈ B, b ∈ AI k (insert j I) ∧ ∃ n, b n ≠ 0 ∧ n % k = j) :
    ∃ TOP : ℤ, ∀ a : Lamps, ∃ f c b, InWin 0 TOP f ∧ c ∈ AI k I ∧ b ∈ B ∧ a = f + c + b := by
  classical
  -- normalized witnesses
  have hw : ∀ j : ℤ, ∃ b' : Lamps, ∃ top : ℤ, (0 ≤ j ∧ j < k ∧ j ∉ I) →
      b' ∈ B ∧ b' ∈ AI k (insert j I) ∧ b' j ≠ 0 ∧ b' top ≠ 0 ∧ top % k = j ∧ j ≤ top ∧
        ∀ n, b' n ≠ 0 → n % k = j → j ≤ n ∧ n ≤ top := by
    intro j
    by_cases hj : 0 ≤ j ∧ j < k ∧ j ∉ I
    · obtain ⟨b, hb, hbI, hbn⟩ := hmax j hj.1 hj.2.1 hj.2.2
      obtain ⟨b', hb', top, h⟩ := normalize hk B hB I hj.1 hj.2.1 hb hbI hbn
      exact ⟨b', top, fun _ => ⟨hb', h⟩⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose bw top hbw using hw
  let J := (Finset.Ico 0 k).filter (fun j => j ∉ I)
  let TOP : ℤ := ∑ j ∈ J, top j
  have hJ : ∀ j, (0 ≤ j ∧ j < k ∧ j ∉ I) → j ∈ J := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj.1, hj.2.1⟩, hj.2.2⟩
  have htop_le : ∀ j, (0 ≤ j ∧ j < k ∧ j ∉ I) → top j ≤ TOP := by
    intro j hj
    apply Finset.single_le_sum (f := top) (fun i hi => ?_) (hJ j hj)
    have hi' := Finset.mem_filter.mp hi
    have := Finset.mem_Ico.mp hi'.1
    have h := hbw i ⟨this.1, this.2, hi'.2⟩
    linarith [h.2.2.2.2.2.1]
  let s : Set ℤ := {n | n % k ∈ I} ∪ Set.Icc 0 TOP
  let G0 : Set Lamps := {v | ∃ n ∈ s, v = Finsupp.single n 1}
  let H : AddSubgroup Lamps := AddSubgroup.closure G0 ⊔ B
  have hgen : ∀ n ∈ s, Finsupp.single n (1 : ZMod 2) ∈ H :=
    fun n hn => le_sup_left (a := AddSubgroup.closure G0) (AddSubgroup.subset_closure ⟨n, hn, rfl⟩)
  have hBH : ∀ b ∈ B, b ∈ H := fun b hb => le_sup_right (a := AddSubgroup.closure G0) hb
  -- every single along a residue `j ∉ I` lies in `H`
  have hres : ∀ j, (0 ≤ j ∧ j < k ∧ j ∉ I) → ∀ p : ℤ, p % k = j →
      Finsupp.single p (1 : ZMod 2) ∈ H := by
    intro j hj
    obtain ⟨hbB, hbI, hbj, hbt, htk, hjt, hsupp⟩ := hbw j hj
    have htT := htop_le j hj
    have hjj : j % k = j := Int.emod_eq_of_lt hj.1 hj.2.1
    -- shift the witness so that its point `q` (of residue `j`) lands on `p`
    have key : ∀ p : ℤ, p % k = j → ∀ q : ℤ, bw j q ≠ 0 → q % k = j → ∀ (lo hi : ℤ),
        (∀ n, n % k = j → lo ≤ n → n ≤ hi → n ≠ p → Finsupp.single n (1 : ZMod 2) ∈ H) →
        (∀ n, n % k = j → j ≤ n - (p - q) → n - (p - q) ≤ top j → n ≠ p → lo ≤ n ∧ n ≤ hi) →
        Finsupp.single p (1 : ZMod 2) ∈ H := by
      intro p hp q hq hqk lo hi hrange hbound
      have hdvd : (p - q) % k = 0 := by rw [Int.sub_emod, hp, hqk]; simp
      set m := (p - q) / k
      have hm : p - q = k * m := by
        have := Int.emod_add_ediv (p - q) k; rw [hdvd] at this; linarith
      let v := shift (k * m) (bw j) + Finsupp.single p 1
      have hv : v ∈ H := by
        apply mem_of_singles
        intro n hn
        simp only [v, Finsupp.add_apply, shift_apply] at hn
        by_cases hnp : n = p
        · exfalso; apply hn
          rw [hnp, ← hm, show p - (p - q) = q by ring, zmod2_eq_one hq]
          simp [CharTwo.add_self_eq_zero]
        · rw [Finsupp.single_apply, if_neg (Ne.symm hnp), add_zero] at hn
          have hres : (n - k * m) % k ∈ insert j I := hbI (n - k * m) hn
          rw [shift_mul_emod] at hres
          rcases Finset.mem_insert.mp hres with hnj | hnI
          · have := hsupp _ hn (by rw [shift_mul_emod]; exact hnj)
            rw [← hm] at this
            have hb := hbound n hnj this.1 this.2 hnp
            exact hrange n hnj hb.1 hb.2 hnp
          · exact hgen n (Or.inl hnI)
      have : Finsupp.single p (1 : ZMod 2) = shift (k * m) (bw j) + v := by
        simp only [v, ← add_assoc, lamps_add_self, zero_add]
      rw [this]
      exact H.add_mem (hBH _ (hB m _ hbB)) hv
    -- upward: `p ≥ 0`, anchoring the top of the witness
    have up : ∀ N : ℕ, ∀ p : ℤ, 0 ≤ p → p < N → p % k = j → Finsupp.single p (1 : ZMod 2) ∈ H := by
      intro N
      induction N with
      | zero => intro p hp0 hpN; omega
      | succ N ih =>
        intro p hp0 hpN hpk
        by_cases hlt : p < N
        · exact ih p hp0 hlt hpk
        by_cases hle : p ≤ TOP
        · exact hgen p (Or.inr ⟨hp0, hle⟩)
        apply key p hpk (top j) hbt htk 0 (p - 1)
        · intro n hnk hn0 hn1 _
          exact ih n hn0 (by omega) hnk
        · intro n _ h1 h2 h3
          constructor <;> omega
    -- downward: anchoring the bottom `j` of the witness
    have down : ∀ N : ℕ, ∀ p : ℤ, -(N : ℤ) ≤ p → p % k = j →
        Finsupp.single p (1 : ZMod 2) ∈ H := by
      intro N
      induction N with
      | zero => intro p hp hpk; exact up (p.toNat + 1) p (by omega) (by omega) hpk
      | succ N ih =>
        intro p hp hpk
        by_cases hlt : -(N : ℤ) ≤ p
        · exact ih p hlt hpk
        apply key p hpk j hbj hjj (p + 1) (p + top j)
        · intro n hnk hn0 hn1 _
          exact ih n (by omega) hnk
        · intro n _ h1 h2 h3
          constructor <;> omega
    intro p hpk
    exact down ((-p).toNat) p (by omega) hpk
  have hall : ∀ n : ℤ, Finsupp.single n (1 : ZMod 2) ∈ H := by
    intro n
    have h0 : 0 ≤ n % k := Int.emod_nonneg n hk.ne'
    have h1 : n % k < k := Int.emod_lt_of_pos n hk
    by_cases hI : n % k ∈ I
    · exact hgen n (Or.inl hI)
    · exact hres (n % k) ⟨h0, h1, hI⟩ n rfl
  refine ⟨TOP, fun a => ?_⟩
  have ha : a ∈ H := mem_of_singles H a fun n _ => hall n
  obtain ⟨u, hu, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp ha
  have hus : ∀ n, u n ≠ 0 → n ∈ s := by
    have : AddSubgroup.closure G0 ≤ supp s := by
      rw [AddSubgroup.closure_le]
      rintro v ⟨n, hn, rfl⟩ i hi
      rw [Finsupp.single_apply] at hi
      split_ifs at hi with h
      · rw [← h]; exact hn
      · exact absurd rfl hi
    exact this hu
  refine ⟨u.filter (fun n => n % k ∉ I), u.filter (fun n => n % k ∈ I), b, ?_, ?_, hb, ?_⟩
  · intro n hn
    by_cases h : n % k ∈ I
    · simp [Finsupp.filter_apply, h] at hn
    · rw [Finsupp.filter_apply, if_pos h] at hn
      rcases hus n hn with h' | h'
      · exact absurd h' h
      · exact ⟨h'.1, h'.2⟩
  · intro n hn
    by_cases h : n % k ∈ I
    · exact h
    · simp [Finsupp.filter_apply, h] at hn
  · rw [add_comm (u.filter _) (u.filter _), Finsupp.filter_pos_add_filter_neg]

end Lamplighter
