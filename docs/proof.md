# All Borel actions of the lamplighter group are hyperfinite (draft)

**Claim.** Let Γ = ℤ₂ ≀ ℤ act in a Borel way on a standard Borel space X. Then the orbit equivalence relation E_Γ is hyperfinite.

The only nontrivial input is the free case, proved by Conley, Jackson, Marks, Seward and Tucker-Drob (CJMST), "Borel asymptotic dimension and hyperfinite equivalence relations", arXiv:2009.06721, Thm 6.4 and Cor. 7.4 (numbering of the current arXiv version). Everything else is standard.

## Notation

- A = ⊕_{i∈ℤ} ℤ₂, with basis e_i. Write Γ = A ⋊ ⟨t⟩, with t e_i t⁻¹ = e_{i+1}.
- σ: A → A is the automorphism a ↦ t a t⁻¹. So σ(e_i) = e_{i+1}, and supp σ^d(a) = supp(a) + d.
- For S ⊆ ℤ, A_S = ⊕_{i∈S} ℤ₂ ≤ A. This group is finite when S is finite.
- m: Γ → ℤ is the homomorphism sending a tⁿ to n. Every g ∈ Γ can be written as g = a t^{m(g)} with a ∈ A.
- R = F₂[t, t⁻¹]. We identify A with R, with the action of t given by σ. Subgroups of A that are σ-invariant are exactly the ideals of R.
- For k ≥ 1, let Γ_k = A ⋊ ⟨t^k⟩. This subgroup has index k in Γ. As an R_k = F₂[t^{±k}]-module, A is free of rank k.

## Standard facts used

- **(H1)** E is hyperfinite iff E is an increasing union of finite Borel equivalence relations. Hyperfiniteness passes to restrictions to Borel sets and to Borel subrelations. If X = ⊔ X_n is a partition into countably many E-invariant Borel sets and each E|X_n is hyperfinite, then E is hyperfinite.
- **(H2)** (Jackson–Kechris–Louveau 2002, Prop. 1.3(vii); the number of F-classes may vary from class to class and need not be bounded) Let F ⊆ E be countable Borel equivalence relations with F hyperfinite, and suppose every E-class is a finite union of F-classes. Then E is hyperfinite.
- **(H3)** Let p: X → Y be a finite-to-one Borel map, F a hyperfinite relation on Y, and E = (p×p)⁻¹(F). Then E is hyperfinite. Proof: if F = ⋃ F_n with each F_n finite, then the relations (p×p)⁻¹(F_n) are finite and increase to E.
- **(H4)** If a countable group L is locally finite, every Borel action of L is hyperfinite. Proof: write L = ⋃ L_n with each L_n finite and increasing; then E_L = ⋃ E_{L_n}. In particular E_A is hyperfinite for every Borel action of Γ.
- **(H5)** (Interval exhaustion; Weiss, Slaman–Steel) Let φ be a Borel automorphism of a standard Borel space Y with no periodic points. Then there are finite Borel equivalence relations F_0 ⊆ F_1 ⊆ … whose union is E_φ, and each F_n-class is an interval {φ^j(y₀) : 0 ≤ j ≤ L}.
  - Proof. Take a vanishing sequence of Borel markers M_0 ⊇ M_1 ⊇ …. Each is a complete section, and their intersection is empty (Kechris–Miller, Lemma 6.7).
  - Let Y' be the set of points y such that, for some n, M_n ∩ [y]_φ is bounded above or bounded below. Then Y' is invariant and Borel. On Y', E_φ is smooth: take the least such n, then the extreme point of M_n on that side (the maximum if M_n ∩ [y]_φ is bounded above, else the minimum), and this gives a Borel transversal s(y). There, F_n has one non-trivial class, the interval {φ^j s : |j| ≤ n}. Every other point of the orbit is a singleton class.
  - Off Y', every M_n meets every orbit unboundedly in both directions. Let F_n-classes be the intervals running from one point of M_n up to, but not including, the next point of M_n.
  - In both cases the classes are finite intervals and the relations increase. They exhaust E_φ because the markers vanish.
- **(H6)** (Induction) Let H ≤ Γ have finite index, and let H act freely on Z in a Borel way. Then Ind = (Γ × Z)/H, where h·(g, z) = (g h⁻¹, h z), is a standard Borel space with a free Borel action of Γ. The map z ↦ [1, z] embeds Z into Ind, and E_H on Z equals E_Γ^{Ind} restricted to the image of Z. So if all free Borel Γ-actions are hyperfinite, then so are all free Borel H-actions.

## Step 0: split by stabilizer

For x ∈ X, write Stab(x) ≤ Γ. The following sets are Γ-invariant and Borel:

- X₁ = {x : Stab(x) ⊄ A}. This is invariant because A is normal. It is Borel because X₁ = ⋃_{g∉A} {x : gx = x}.
- X₂ = X ∖ X₁.

Define π: X → Sub(A) ⊆ 2^A by π(x) = Stab(x) ∩ A. The map π is Borel. Because A is abelian and Stab(gx) = g Stab(x) g⁻¹,

  **π(g x) = σ^{m(g)}(π(x)) for all g ∈ Γ.**  (★)

Now split X₂ further, into Γ-invariant Borel sets:

- X₂^{per} = {x ∈ X₂ : σ^k π(x) = π(x) for some k ≥ 1}.
- X₂^{ap} = X₂ ∖ X₂^{per}.

By (H1), it suffices to prove that E_Γ is hyperfinite on each of X₁, X₂^{ap} and X₂^{per}.

## Step 1: X₁ (some stabilizer element moves the lamplighter)

Let x ∈ X₁. Then some h = f t^{n₀} ∈ Stab(x) has n₀ ≠ 0. Replacing h by h⁻¹ if needed, we may take n₀ ≥ 1. Then t^{n₀} x = f⁻¹ x.

So for every j, t^{j+n₀} x = t^j f⁻¹ x = σ^j(f⁻¹) t^j x ∈ A t^j x. Hence the orbit Γx = ⋃_j A t^j x is the union of the at most n₀ sets A t^j x with 0 ≤ j < n₀.

Every E_Γ-class in X₁ is therefore a finite union of E_A-classes. E_A is hyperfinite by (H4), so E_Γ|X₁ is hyperfinite by (H2).

## Step 2: X₂^{ap} (a free ℤ-factor)

Let Y ⊆ Sub(A) be the set of subgroups B whose σ-orbit is infinite. Then Y is σ-invariant and Borel, σ|Y has no periodic points, and π maps X₂^{ap} into Y. Take the relations F_n from (H5) applied to (Y, σ).

For x ∈ X₂^{ap} and each n:

- J_n(x) is the F_n-class of π(x). It is an interval {σ^j(B₀) : 0 ≤ j ≤ L_n(x)}.
- k_n(x) ∈ [0, L_n(x)] is the index with π(x) = σ^{k_n(x)}(B₀). It is unique because the orbit is aperiodic.
- b_n(x) = t^{−k_n(x)} x is the *base point*. By (★), π(b_n(x)) = B₀ is the left end of J_n(x).

All of these are Borel functions of x. Also, if x E_Γ y and y = a t^m x, then (★) gives π(y) = σ^m π(x). If in addition J_n(x) = J_n(y), then k_n(y) = k_n(x) + m.

Put S_n(x) = [−(L_n(x) + n), n] ⊆ ℤ and define

  x R_n y  :⇔  J_n(x) = J_n(y)  and  b_n(y) ∈ A_{S_n(x)} · b_n(x).

**R_n is a finite Borel equivalence relation contained in E_Γ.**

- It is an equivalence relation because A_S is a group and S_n(x) depends only on J_n(x).
- It is contained in E_Γ because y = t^{k_n(y)} b_n(y) ∈ Γ b_n(x) = Γ x.
- Its classes are finite: every y in the class of x has the form t^k u with k ∈ [0, L_n(x)] and u in the finite set A_{S_n(x)} b_n(x).

**The R_n increase.** Suppose x R_n y. Then J_n(x) ⊆ J_{n+1}(x) = J_{n+1}(y). Let d ≥ 0 be the offset of the left end of J_n inside J_{n+1}, so that d + L_n ≤ L_{n+1} and b_{n+1}(·) = t^{−d} b_n(·) for both x and y.

If b_n(y) = a b_n(x) with a ∈ A_{S_n}, then

  b_{n+1}(y) = t^{−d} a t^{d} b_{n+1}(x) = σ^{−d}(a) b_{n+1}(x).

Here supp σ^{−d}(a) ⊆ [−(L_n + n) − d, n − d] ⊆ [−(L_{n+1} + n + 1), n + 1] = S_{n+1}. So x R_{n+1} y.

**The R_n exhaust E_Γ.** Let y = a t^m x with a ∈ A. For all large n we have J_n(x) = J_n(y), because the F_n exhaust E_σ. Writing k = k_n(y) = k_n(x) + m, we get

  b_n(y) = t^{−k} a t^{m} t^{k_n(x)} b_n(x) = t^{−k} a t^{k} b_n(x) = σ^{−k}(a) b_n(x).

Since 0 ≤ k ≤ L_n, supp σ^{−k}(a) ⊆ [min supp a − L_n, max supp a]. This is contained in S_n as soon as n ≥ max |supp a|.

Hence E_Γ|X₂^{ap} = ⋃_n R_n is hyperfinite.

*Remark.* This step only uses a Borel map π that satisfies (★) and takes values in a free ℤ-space. Any action of Γ with a free ℤ-factor through m: Γ → ℤ is therefore hyperfinite.

## Step 3: X₂^{per} (periodic stabilizers)

For k ≥ 1, let X^{(k)} be the set of x ∈ X₂^{per} whose minimal σ-period of π(x) is exactly k. These sets are Γ-invariant, Borel and partition X₂^{per}. Fix k.

**Restrict to Γ_k.** We have E_{Γ_k} ⊆ E_Γ, and every Γ-orbit is a union of at most k Γ_k-orbits. By (H2), it suffices to show E_{Γ_k}|X^{(k)} is hyperfinite.

**Stabilizers are constant along Γ_k-orbits.** For x ∈ X^{(k)}, Stab_{Γ_k}(x) = Stab(x) = π(x) =: B, since Stab(x) ⊆ A ⊆ Γ_k. Because σ^k B = B, B is normal in Γ_k. Hence Stab_{Γ_k}(g x) = B for all g ∈ Γ_k.

**Only countably many stabilizers occur.** B is an R_k-submodule of A ≅ R_k^k. R_k is Noetherian, so every submodule is finitely generated, and there are only countably many submodules. The sets X^{(k)}_B = {x ∈ X^{(k)} : Stab(x) = B} are Γ_k-invariant and Borel, and they partition X^{(k)}. By (H1), fix one B.

**The quotient group acts freely.** On X^{(k)}_B, the group Q = Γ_k / B acts freely in a Borel way. Here Q = M ⋊ ⟨s⟩ with M = A/B, s = image of t^k, and M a finitely generated module over the PID R_k = F₂[s^{±1}].

- Write M ≅ R_k^r ⊕ T, where T is the torsion submodule. T is s-invariant, so T ⊴ Q.
- T is finite, being a finitely generated torsion module over F₂[s^{±1}].
- Q/T ≅ R_k^r ⋊ ⟨s⟩ ≅ (ℤ₂^r) ≀ ℤ.

**Pass to the quotient by T.** Since T is finite, X^{(k)}_B / T is standard Borel and the quotient map p is finite-to-one. Q/T acts on X^{(k)}_B / T in a Borel way, and the action is free: if q[x] = [x], then q x = τ x for some τ ∈ T, so τ⁻¹q ∈ Stab_Q(x) = 1 and q ∈ T. Also E_Q = (p×p)⁻¹(E_{Q/T}). By (H3), it suffices that free Borel actions of (ℤ₂^r) ≀ ℤ are hyperfinite.

**The free actions of (ℤ₂^r) ≀ ℤ.**

- If r = 0, the group is ℤ, and free ℤ-actions are hyperfinite (Weiss).
- If r ≥ 1, (ℤ₂^r) ≀ ℤ ≅ A ⋊ ⟨t^r⟩ = Γ_r. This is the regrouping ⊕_i ℤ₂ = ⊕_j ℤ₂^r into blocks of r consecutive coordinates. It is a subgroup of index r in Γ, so (H6) and CJMST (free Borel actions of ℤ₂ ≀ ℤ are hyperfinite) finish this case.

∎

## Things to double-check

1. The exact form and citation of (H2). Some sources state it as: "If E ⊆ F, E hyperfinite, and [F : E] < ∞ on each class, then F is hyperfinite."
2. That the sets X^{(k)}_B are Borel. Membership requires bx = x for all b ∈ B and ax ≠ x for all a ∉ B. These are countably many Borel conditions.
3. That the CJMST free result covers all free Borel actions on standard Borel spaces, with no compactness or continuity assumption. Cor. 7.4 states exactly this.
