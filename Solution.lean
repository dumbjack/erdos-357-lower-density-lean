/-
Copyright 2026 Hong Haomiao (formalized by Gemini Neon).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Formal Proof of Erdős Problem 357 — Lower Density Zero for Infinite Distinct-Sum Sequences

Formalized in Lean 4 by **Gemini Neon** (maintained by Hong Haomiao / `@dumbjack`)
for `Erdos357.erdos_357.variants.infinite_set_lower_density` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/357.lean`, upstream commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Mathematical Overview

Let $A : \mathbb{N} \to \mathbb{N}$ be strictly increasing with all consecutive interval sums
distinct.

1. **Prefix sums form a Sidon set**: Since $\emptyset$ and $\{0\}$ are both order-connected,
   $A(0) \ge 1$, so the prefix sums $s(k) = \sum_{i < k} A(i)$ are strictly increasing and all
   positive differences $s(j) - s(i) = \sum_{i \le x < j} A(x)$ ($i < j$) are pairwise distinct.
2. **Positive lower density implies quadratic prefix-sum growth**: If
   $\underline{d}(\mathrm{range}\,A) > 0$, then $A(k) \le D k + E$ for all $k$, whence
   $s(m) \le C m^2$ for all $m$ for some integer $C \ge 2$.
3. **Erdős–Stöhr multi-scale annulus contradiction**: Let $S(X) = \{k \mid s(k) \le X\}$.
   - Since $s$ is strictly increasing with $s(m) \le C m^2$, $C |S(X)|^2 > X$.
   - Distinct positive differences give $|S(X)|^2 \le 4 X$ for all $X \ge 1$.
   - Setting $R = 16 C$, $T = 2 R$, $M = 64 C \cdot R^{T+1}$, and $N_t = R^t M$, each annulus
     $A_t = S(N_t) \setminus S(N_{t-1})$ ($1 \le t \le T$) satisfies $|A_t|^2 > 4 N_{t-1}$ and
     $2 K_t < |A_t|$ where $K_t = N_t / M + 1 = R^t + 1$.
   - Partitioning $A_t$ into $K_t$ buckets of width $M$ and applying Cauchy–Schwarz yields
     $2 R |P_t| > M$ pairs $(i, j) \in A_t^2$ with $0 < s(j) - s(i) < M$.
   - Summing over the $T = 2R$ disjoint annuli gives $\sum_{t=1}^T |P_t| > M$, contradicting
     injectivity of $(i, j) \mapsto s(j) - s(i)$ into $\{1, \dots, M\}$.
-/

@[expose] public section

open Filter

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the lower
density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

namespace Erdos357

def HasDistinctSums {ι α : Type*} [Preorder ι] [AddCommMonoid α] (a : ι → α) : Prop :=
  {J : Finset ι | (J : Set ι).OrdConnected}.InjOn (fun J ↦ ∑ x ∈ J, a x)

private lemma lowerDensity_nonneg_nat (S : Set ℕ) : 0 ≤ S.lowerDensity := by
  rw [Set.lowerDensity, Filter.liminf_eq]
  exact (em _).elim (le_csSup · <| .of_forall fun _ ↦ by positivity)
    (Real.sSup_of_not_bddAbove · |>.ge)

private lemma partialDensity_le_one_nat (S : Set ℕ) (b : ℕ) : S.partialDensity Set.univ b ≤ 1 := by
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ Set.inter_subset_right)

private lemma pos_of_hasDistinctSums (A : ℕ → ℕ) (hmono : StrictMono A)
    (hdist : HasDistinctSums A) (i : ℕ) : 0 < A i := by
  have h0 : A 0 ≠ 0 := by
    intro hzero
    have hEmpty : ((∅ : Finset ℕ) : Set ℕ).OrdConnected := by
      simp only [Finset.coe_empty]
      exact Set.ordConnected_empty
    have hSing : (({0} : Finset ℕ) : Set ℕ).OrdConnected := by
      simp only [Finset.coe_singleton]
      exact Set.ordConnected_singleton
    have heq : (∅ : Finset ℕ) = ({0} : Finset ℕ) :=
      hdist hEmpty hSing (by simp [hzero])
    exact Finset.empty_ne_singleton 0 heq
  have hle : A 0 ≤ A i := hmono.monotone (Nat.zero_le i)
  omega

private def prefixSum (A : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, A i

private lemma prefixSum_strictMono (A : ℕ → ℕ) (hmono : StrictMono A)
    (hdist : HasDistinctSums A) : StrictMono (prefixSum A) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  simp only [prefixSum, Finset.sum_range_succ]
  have hpos := pos_of_hasDistinctSums A hmono hdist k
  omega

private lemma prefixSum_sub_eq_sum_Ico (A : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    prefixSum A j - prefixSum A i = ∑ x ∈ Finset.Ico i j, A x := by
  have hadd : prefixSum A i + ∑ x ∈ Finset.Ico i j, A x = prefixSum A j := by
    simp only [prefixSum]
    rw [← Finset.sum_union (Finset.disjoint_iff_ne.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at ha hb; omega)]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  omega

private lemma prefixSum_distinct_diffs (A : ℕ → ℕ) (hdist : HasDistinctSums A)
    {i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ < j₁) (h2 : i₂ < j₂)
    (heq : prefixSum A j₁ - prefixSum A i₁ = prefixSum A j₂ - prefixSum A i₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  rw [prefixSum_sub_eq_sum_Ico A h1.le, prefixSum_sub_eq_sum_Ico A h2.le] at heq
  have hc1 : ((Finset.Ico i₁ j₁ : Finset ℕ) : Set ℕ).OrdConnected := by
    rw [Finset.coe_Ico]
    exact Set.ordConnected_Ico
  have hc2 : ((Finset.Ico i₂ j₂ : Finset ℕ) : Set ℕ).OrdConnected := by
    rw [Finset.coe_Ico]
    exact Set.ordConnected_Ico
  have hIco : Finset.Ico i₁ j₁ = Finset.Ico i₂ j₂ := hdist hc1 hc2 heq
  have hi₁_mem : i₁ ∈ Finset.Ico i₂ j₂ := hIco ▸ Finset.mem_Ico.mpr ⟨le_rfl, h1⟩
  have hi₂_mem : i₂ ∈ Finset.Ico i₁ j₁ := hIco.symm ▸ Finset.mem_Ico.mpr ⟨le_rfl, h2⟩
  have hi : i₁ = i₂ := le_antisymm (Finset.mem_Ico.mp hi₂_mem).1 (Finset.mem_Ico.mp hi₁_mem).1
  have hcard : (Finset.Ico i₁ j₁).card = (Finset.Ico i₂ j₂).card := congrArg Finset.card hIco
  simp only [Nat.card_Ico] at hcard
  exact ⟨hi, by omega⟩

private lemma exists_quadratic_prefix_bound (A : ℕ → ℕ) (hmono : StrictMono A)
    (hpos : 0 < (Set.range A).lowerDensity) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ m : ℕ, prefixSum A m ≤ C * m ^ 2 := by
  set d := (Set.range A).lowerDensity with hd_def
  have hd_half : d / 2 < d := by linarith
  have hliminf : d / 2 < atTop.liminf (fun b : ℕ ↦ (Set.range A).partialDensity Set.univ b) := hd_half
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun b : ℕ ↦ (Set.range A).partialDensity Set.univ b) := by
    refine ⟨0, ?_⟩
    rw [Filter.eventually_map]
    exact Filter.Eventually.of_forall fun b ↦ by positivity
  have hev : ∀ᶠ b : ℕ in atTop, d / 2 < (Set.range A).partialDensity Set.univ b :=
    Filter.eventually_lt_of_lt_liminf hliminf hbdd
  rw [Filter.eventually_atTop] at hev
  obtain ⟨B₀, hB₀⟩ := hev
  obtain ⟨D, hD⟩ := exists_nat_gt (2 / d)
  set D' := max D 2
  have hD'_ge : 2 ≤ D' := le_max_right D 2
  have hD'_inv : (1 : ℝ) / (D' : ℝ) < d / 2 := by
    have hD'_gt : 2 / d < (D' : ℝ) := lt_of_lt_of_le hD (by exact_mod_cast le_max_left D 2)
    have hD'_pos : (0 : ℝ) < (D' : ℝ) := by positivity
    rw [div_lt_div_iff₀ hD'_pos (by norm_num : (0 : ℝ) < 2)]
    rw [div_lt_iff₀ hpos] at hD'_gt
    linarith
  have hlin_large : ∀ k : ℕ, B₀ ≤ k → A k ≤ D' * (k + 1) := by
    intro k hk
    have hAk_ge : B₀ ≤ A k + 1 := by
      have hki : k ≤ A k := hmono.id_le k
      omega
    have hpd := hB₀ (A k + 1) hAk_ge
    have hlt : (1 : ℝ) / (D' : ℝ) < (Set.range A).partialDensity Set.univ (A k + 1) :=
      lt_trans hD'_inv hpd
    have hnum : ((Set.range A ∩ Set.univ) ∩ Set.Iio (A k + 1)).ncard = k + 1 := by
      have hset : (Set.range A ∩ Set.univ) ∩ Set.Iio (A k + 1) =
          ((Finset.range (k + 1)).image A : Set ℕ) := by
        ext x
        simp only [Set.inter_univ, Set.mem_inter_iff, Set.mem_range, Set.mem_Iio,
          Finset.coe_image, Finset.coe_range, Set.mem_image]
        constructor
        · rintro ⟨⟨j, rfl⟩, hj⟩
          refine ⟨j, ?_, rfl⟩
          by_contra hge
          push Not at hge
          have : A (k + 1) ≤ A j := hmono.monotone hge
          have : A k < A (k + 1) := hmono (Nat.lt_succ_self k)
          omega
        · rintro ⟨j, hj, rfl⟩
          refine ⟨⟨j, rfl⟩, ?_⟩
          have : A j ≤ A k := hmono.monotone (by omega)
          omega
      rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hmono.injective,
        Finset.card_range]
    have hden : (Set.univ ∩ Set.Iio (A k + 1)).ncard = A k + 1 := by
      have hset : (Set.univ ∩ Set.Iio (A k + 1) : Set ℕ) = ((Finset.range (A k + 1) : Finset ℕ) : Set ℕ) := by
        ext x
        simp [Set.mem_Iio]
      rw [hset, Set.ncard_coe_finset, Finset.card_range]
    simp only [Set.partialDensity, hnum, hden] at hlt
    have hD'_pos : (0 : ℝ) < (D' : ℝ) := by positivity
    have hAk_pos : (0 : ℝ) < ((A k + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_div_iff₀ hD'_pos hAk_pos] at hlt
    have hnat : A k + 1 < D' * (k + 1) := by
      have hcast : ((A k + 1 : ℕ) : ℝ) < ((D' * (k + 1) : ℕ) : ℝ) := by
        have h1 : ((A k + 1 : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) * (D' : ℝ) := by linarith
        rw [Nat.cast_mul, mul_comm]
        exact h1
      exact_mod_cast hcast
    omega
  set E := A B₀ + D'
  have hall : ∀ k : ℕ, A k ≤ D' * k + E := by
    intro k
    by_cases hk : B₀ ≤ k
    · have h1 := hlin_large k hk
      have h2 : D' * (k + 1) = D' * k + D' := by ring
      omega
    · have : A k ≤ A B₀ := hmono.monotone (by omega)
      omega
  refine ⟨D' + E, by omega, fun m ↦ ?_⟩
  calc
    prefixSum A m = ∑ i ∈ Finset.range m, A i := rfl
    _ ≤ ∑ i ∈ Finset.range m, (D' * m + E) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_range] at hi
      have := hall i
      nlinarith
    _ = m * (D' * m + E) := by simp [Finset.sum_const]
    _ ≤ (D' + E) * m ^ 2 := by
      cases m with
      | zero => simp
      | succ m' =>
        have h1 : E ≤ E * (m' + 1) := Nat.le_mul_of_pos_right E (Nat.succ_pos m')
        calc
          (m' + 1) * (D' * (m' + 1) + E) ≤ (m' + 1) * (D' * (m' + 1) + E * (m' + 1)) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _)
          _ = (D' + E) * (m' + 1) ^ 2 := by ring

private lemma sidon_count_upper (s : ℕ → ℕ) (hs : StrictMono s)
    (hdiff : ∀ {i₁ j₁ i₂ j₂}, i₁ < j₁ → i₂ < j₂ → s j₁ - s i₁ = s j₂ - s i₂ → i₁ = i₂ ∧ j₁ = j₂)
    (X : ℕ) (hX : 1 ≤ X) (q : ℕ) (hq : ∀ k < q, s k ≤ X) :
    q ^ 2 ≤ 4 * X := by
  set pairs := ((Finset.range q) ×ˢ (Finset.range q)).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
  have hcard_pairs : 2 * pairs.card = q * (q - 1) := by
    have hbij : pairs.card = ∑ j ∈ Finset.range q, j := by
      have hpart : pairs = (Finset.range q).biUnion (fun j ↦ (Finset.range j).image (fun i ↦ (i, j))) := by
        ext ⟨i, j⟩
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hi, hj⟩, hij⟩
          exact ⟨j, hj, i, hij, rfl, rfl⟩
        · rintro ⟨j', hj', i', hi', rfl, rfl⟩
          exact ⟨⟨by omega, hj'⟩, hi'⟩
      rw [hpart, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro j _
        rw [Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h), Finset.card_range]
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_image] at hp1 hp2
        obtain ⟨_, _, h1⟩ := hp1
        obtain ⟨_, _, h2⟩ := hp2
        exact hne ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm)
    rw [hbij]
    clear hbij pairs hq
    induction q with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases m with
      | zero => simp
      | succ m' =>
        simp only [Nat.add_sub_cancel]
        ring
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ s p.2 - s p.1) (pairs : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, pairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hp₁ hp₂
    obtain ⟨h1, h2⟩ := hdiff hp₁.2 hp₂.2 heq
    exact Prod.ext h1 h2
  have hmaps : Finset.image (fun p : ℕ × ℕ ↦ s p.2 - s p.1) pairs ⊆ Finset.Icc 1 X := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := hd
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have hlt : s i < s j := hs hp.2
    have hle : s j ≤ X := hq j hp.1.2
    rw [Finset.mem_Icc]
    dsimp only
    omega
  have hle_X : pairs.card ≤ X := by
    calc
      pairs.card = (Finset.image (fun p : ℕ × ℕ ↦ s p.2 - s p.1) pairs).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 X).card := Finset.card_le_card hmaps
      _ = X := by simp
  have hq2 : q * (q - 1) ≤ 2 * X := by omega
  by_cases hq_ge : 2 ≤ q
  · have : q ≤ 2 * (q - 1) := by omega
    nlinarith
  · have : q ≤ 1 := by omega
    nlinarith

private lemma cauchy_schwarz_nat {ι : Type*} (S : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ S, f i) ^ 2 ≤ S.card * ∑ i ∈ S, (f i) ^ 2 := by
  have h : (∑ i ∈ S, (f i : ℤ)) ^ 2 ≤ (S.card : ℤ) * ∑ i ∈ S, (f i : ℤ) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℤ)) (fun i ↦ (f i : ℤ))
    simpa using hcs
  exact_mod_cast h

private lemma sidon_no_quadratic_growth (s : ℕ → ℕ) (hs : StrictMono s)
    (hdiff : ∀ {i₁ j₁ i₂ j₂}, i₁ < j₁ → i₂ < j₂ → s j₁ - s i₁ = s j₂ - s i₂ → i₁ = i₂ ∧ j₁ = j₂)
    (C : ℕ) (hC : 2 ≤ C) (hquad : ∀ m : ℕ, s m ≤ C * m ^ 2) : False := by
  -- Counting function q(X) = least k with X < s k
  have hex : ∀ X : ℕ, ∃ k : ℕ, X < s k := fun X ↦ ⟨X + 1, lt_of_lt_of_le (Nat.lt_succ_self X) (hs.id_le (X + 1))⟩
  let q : ℕ → ℕ := fun X ↦ Nat.find (hex X)
  have hq_gt : ∀ X : ℕ, X < s (q X) := fun X ↦ Nat.find_spec (hex X)
  have hq_le : ∀ X k : ℕ, k < q X → s k ≤ X := by
    intro X k hk
    have hnot : ¬ X < s k := Nat.find_min (hex X) hk
    omega
  have hq_lb : ∀ X : ℕ, X < C * (q X) ^ 2 := fun X ↦ lt_of_lt_of_le (hq_gt X) (hquad (q X))
  have hq_ub : ∀ X : ℕ, 1 ≤ X → (q X) ^ 2 ≤ 4 * X :=
    fun X hX ↦ sidon_count_upper s hs hdiff X hX (q X) (hq_le X)
  have hq_mono : Monotone q := by
    intro X Y hXY
    by_contra hlt
    push Not at hlt
    have h1 : s (q Y) ≤ X := hq_le X (q Y) hlt
    have h2 : Y < s (q Y) := hq_gt Y
    omega
  -- Parameters for the multi-scale annulus contradiction
  set R : ℕ := 16 * C
  have hR_ge : 32 ≤ R := by omega
  set T : ℕ := 2 * R
  set M : ℕ := 64 * C * R ^ (T + 1)
  have hM_pos : 1 ≤ M := by
    have hpow : 1 ≤ R ^ (T + 1) := Nat.one_le_pow (T + 1) R (by omega)
    dsimp only [M]
    nlinarith
  let N : ℕ → ℕ := fun t ↦ R ^ t * M
  have hN_pos : ∀ t : ℕ, 1 ≤ N t := fun t ↦ by
    have : 1 ≤ R ^ t := Nat.one_le_pow t R (by omega)
    dsimp only [N]
    nlinarith
  have hN_succ : ∀ t : ℕ, N (t + 1) = R * N t := fun t ↦ by
    dsimp only [N]
    rw [pow_succ']
    ring
  -- For each t ∈ {0, ..., T-1}, annulus A_t = Ico (q (N t)) (q (N (t+1)))
  let Aset : ℕ → Finset ℕ := fun t ↦ Finset.Ico (q (N t)) (q (N (t + 1)))
  let Pset : ℕ → Finset (ℕ × ℕ) := fun t ↦
    ((Aset t) ×ˢ (Aset t)).filter (fun p ↦ p.1 < p.2 ∧ s p.2 - s p.1 < M)
  -- Lower bound on |Pset t| for every t < T
  have hP_lb : ∀ t < T, M < 2 * R * (Pset t).card := by
    intro t ht
    set q1 := q (N t)
    set q2 := q (N (t + 1))
    have hq1_ub : q1 ^ 2 ≤ 4 * N t := hq_ub (N t) (hN_pos t)
    have hq2_lb : 16 * N t < q2 ^ 2 := by
      have h : N (t + 1) < C * q2 ^ 2 := hq_lb (N (t + 1))
      rw [hN_succ t] at h
      have hR_def : R = 16 * C := rfl
      rw [hR_def] at h
      nlinarith
    have hq2_gt_2q1 : 2 * q1 < q2 := by nlinarith
    set a := q2 - q1
    have ha_card : (Aset t).card = a := by
      simp [Aset, Nat.card_Ico, a, q1, q2]
    have ha_sq : 4 * N t < a ^ 2 := by
      have h2a : q2 < 2 * a := by omega
      nlinarith
    -- Bucket Aset t by s(k) / M into K = R^(t+1) + 1 buckets
    set K : ℕ := R ^ (t + 1) + 1
    let B : ℕ → Finset ℕ := fun r ↦ (Aset t).filter (fun k ↦ s k / M = r)
    have hB_cover : ∀ k ∈ Aset t, s k / M < K := by
      intro k hk
      simp only [Aset, Finset.mem_Ico] at hk
      have hsk : s k ≤ N (t + 1) := hq_le (N (t + 1)) k hk.2
      have hdiv : s k / M ≤ N (t + 1) / M := Nat.div_le_div_right hsk
      have hNM : N (t + 1) / M = R ^ (t + 1) := by
        dsimp only [N]
        exact Nat.mul_div_cancel (R ^ (t + 1)) (by omega : 0 < M)
      omega
    have hsum_B : ∑ r ∈ Finset.range K, (B r).card = a := by
      rw [← ha_card, ← Finset.card_biUnion]
      · congr 1
        ext k
        simp only [Finset.mem_biUnion, Finset.mem_range, B, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hk, _⟩; exact hk
        · intro hk; exact ⟨s k / M, hB_cover k hk, hk, rfl⟩
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [B, Finset.mem_filter] at hk1 hk2
        exact hne (hk1.2.symm.trans hk2.2)
    -- Every pair of distinct elements i < j in the same bucket B r belongs to Pset t
    let BP : ℕ → Finset (ℕ × ℕ) := fun r ↦ ((B r) ×ˢ (B r)).filter (fun p ↦ p.1 < p.2)
    have hBP_sub : (Finset.range K).biUnion BP ⊆ Pset t := by
      intro ⟨i, j⟩ hp
      simp only [Finset.mem_biUnion, Finset.mem_range, BP, Finset.mem_filter,
        Finset.mem_product, B] at hp
      obtain ⟨r, _, ⟨⟨hi, hri⟩, ⟨hj, hrj⟩⟩, hij⟩ := hp
      simp only [Pset, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hi, hj⟩, hij, ?_⟩
      have h1 := Nat.div_add_mod (s i) M
      have h2 := Nat.div_add_mod (s j) M
      have hmod_j := Nat.mod_lt (s j) (by omega : 0 < M)
      rw [hri] at h1
      rw [hrj] at h2
      omega
    have hBP_disj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) BP := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ hp1 hp2
      simp only [BP, Finset.mem_filter, Finset.mem_product, B] at hp1 hp2
      exact hne (hp1.1.1.2.symm.trans hp2.1.1.2)
    have hBP_card : ∀ r : ℕ, 2 * (BP r).card = (B r).card * ((B r).card - 1) := by
      intro r
      have hord : ∀ (S : Finset ℕ), 2 * ((S ×ˢ S).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)).card =
          S.card * (S.card - 1) := by
        intro S
        set F1 := (S ×ˢ S).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
        set F2 := (S ×ˢ S).filter (fun p : ℕ × ℕ ↦ p.2 < p.1)
        have hdisj : Disjoint F1 F2 := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [F1, F2, Finset.mem_filter] at hp1 hp2
          omega
        have heq_card : F1.card = F2.card := by
          apply Finset.card_bij (fun p _ ↦ (p.2, p.1))
          · intro p hp
            simp only [F1, F2, Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
          · intro p₁ _ p₂ _ h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.2 h.1
          · intro p hp
            simp only [F1, F2, Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
        have hunion : F1 ∪ F2 = S.offDiag := by
          ext ⟨x, y⟩
          simp only [F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
            Finset.mem_offDiag]
          constructor
          · rintro (⟨⟨hx, hy⟩, hlt⟩ | ⟨⟨hx, hy⟩, hgt⟩)
            · exact ⟨hx, hy, by omega⟩
            · exact ⟨hx, hy, by omega⟩
          · rintro ⟨hx, hy, hne⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨⟨hx, hy⟩, hlt⟩
            · exact Or.inr ⟨⟨hx, hy⟩, hgt⟩
        have htot : (F1 ∪ F2).card = S.card * S.card - S.card := by
          rw [hunion, Finset.offDiag_card]
        rw [Finset.card_union_of_disjoint hdisj, ← heq_card] at htot
        have hsub : S.card * S.card - S.card = S.card * (S.card - 1) := by
          cases hSc : S.card with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            rw [Nat.mul_succ]
            omega
        omega
      exact hord (B r)
    have h2P_ge : ∑ r ∈ Finset.range K, ((B r).card ^ 2) ≤ 2 * (Pset t).card + a := by
      have hcard_le : ∑ r ∈ Finset.range K, (BP r).card ≤ (Pset t).card := by
        rw [← Finset.card_biUnion hBP_disj]
        exact Finset.card_le_card hBP_sub
      have hsum2 : ∑ r ∈ Finset.range K, (B r).card ^ 2 =
          ∑ r ∈ Finset.range K, (2 * (BP r).card + (B r).card) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [hBP_card r]
        cases hbr : (B r).card with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel]
          ring
      rw [hsum2, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_B]
      omega
    have hcs : a ^ 2 ≤ K * ∑ r ∈ Finset.range K, (B r).card ^ 2 := by
      have h := cauchy_schwarz_nat (Finset.range K) (fun r ↦ (B r).card)
      rw [hsum_B, Finset.card_range] at h
      exact h
    -- Show 2 * K < a
    have hK_le : K ≤ 2 * R ^ (t + 1) := by
      have : 1 ≤ R ^ (t + 1) := Nat.one_le_pow (t + 1) R (by omega)
      omega
    have h2K_lt_a : 2 * K < a := by
      have hpow_le : R ^ (t + 2) ≤ R ^ (T + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h4K2 : (2 * K) ^ 2 ≤ 16 * R ^ (2 * t + 2) := by
        have h1 : 2 * K ≤ 4 * R ^ (t + 1) := by omega
        have h2 : (4 * R ^ (t + 1)) ^ 2 = 16 * R ^ (2 * t + 2) := by
          rw [mul_pow, ← pow_mul]
          ring
        nlinarith
      have hpow_split : R ^ (2 * t + 2) = R ^ t * R ^ (t + 2) := by
        rw [← pow_add]
        congr 1
        omega
      have h16_le : 16 * R ^ (2 * t + 2) ≤ 4 * N t := by
        rw [hpow_split]
        have h1 : 16 * R ^ (t + 2) ≤ 4 * M := by
          have h1a : 16 * R ^ (t + 2) ≤ (4 * (64 * C)) * R ^ (T + 1) :=
            Nat.mul_le_mul (by omega) hpow_le
          have h1b : (4 * (64 * C)) * R ^ (T + 1) = 4 * M := by
            dsimp only [M]
            ring
          omega
        calc
          16 * (R ^ t * R ^ (t + 2)) = R ^ t * (16 * R ^ (t + 2)) := by ring
          _ ≤ R ^ t * (4 * M) := Nat.mul_le_mul_left (R ^ t) h1
          _ = 4 * N t := by dsimp only [N]; ring
      nlinarith
    -- Combine: a^2 ≤ K * (2 * |Pset t| + a) and 2 * K < a implies a^2 < 4 * K * |Pset t|
    have h4KP : a ^ 2 < 4 * (K * (Pset t).card) := by
      have h1 : a ^ 2 ≤ 2 * (K * (Pset t).card) + K * a := by
        have h1a : a ^ 2 ≤ K * (2 * (Pset t).card + a) := le_trans hcs (Nat.mul_le_mul_left K h2P_ge)
        have h1b : K * (2 * (Pset t).card + a) = 2 * (K * (Pset t).card) + K * a := by ring
        omega
      have h2 : 2 * (K * a) < a ^ 2 := by
        rw [sq]
        nlinarith
      omega
    have hKP : N t < K * (Pset t).card := by omega
    have hK_le2 : K ≤ 2 * R * R ^ t := by
      have hpow : R ^ (t + 1) = R * R ^ t := pow_succ' R t
      calc
        K ≤ 2 * R ^ (t + 1) := hK_le
        _ = 2 * (R * R ^ t) := by rw [hpow]
        _ = 2 * R * R ^ t := by ring
    have hmul : R ^ t * M < R ^ t * (2 * R * (Pset t).card) := by
      calc
        R ^ t * M = N t := rfl
        _ < K * (Pset t).card := hKP
        _ ≤ (2 * R * R ^ t) * (Pset t).card := Nat.mul_le_mul_right _ hK_le2
        _ = R ^ t * (2 * R * (Pset t).card) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Now sum |Pset t| over t ∈ range T: pairwise disjoint, injecting into {1, ..., M}
  have hP_disj : Set.PairwiseDisjoint (Finset.range T : Set ℕ) Pset := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hp1 hp2
    simp only [Pset, Finset.mem_filter, Finset.mem_product, Aset, Finset.mem_Ico] at hp1 hp2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : N (t₁ + 1) ≤ N t₂ := by
        dsimp only [N]
        exact Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by omega) hlt)
      have hqle : q (N (t₁ + 1)) ≤ q (N t₂) := hq_mono hle
      omega
    · have hle : N (t₂ + 1) ≤ N t₁ := by
        dsimp only [N]
        exact Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by omega) hgt)
      have hqle : q (N (t₂ + 1)) ≤ q (N t₁) := hq_mono hle
      omega
  set allP := (Finset.range T).biUnion Pset
  have hinj_all : Set.InjOn (fun p : ℕ × ℕ ↦ s p.2 - s p.1) (allP : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, allP, Finset.mem_biUnion, Pset, Finset.mem_filter] at hp₁ hp₂
    obtain ⟨_, _, _, h1, _⟩ := hp₁
    obtain ⟨_, _, _, h2, _⟩ := hp₂
    obtain ⟨ha, hb⟩ := hdiff h1 h2 heq
    exact Prod.ext ha hb
  have hmaps_all : Finset.image (fun p : ℕ × ℕ ↦ s p.2 - s p.1) allP ⊆ Finset.Icc 1 M := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := hd
    simp only [allP, Finset.mem_biUnion, Pset, Finset.mem_filter] at hp
    obtain ⟨_, _, _, hij, hltM⟩ := hp
    have hlt : s i < s j := hs hij
    rw [Finset.mem_Icc]
    dsimp only
    omega
  have hsum_le_M : ∑ t ∈ Finset.range T, (Pset t).card ≤ M := by
    rw [← Finset.card_biUnion hP_disj]
    calc
      allP.card = (Finset.image (fun p : ℕ × ℕ ↦ s p.2 - s p.1) allP).card :=
        (Finset.card_image_of_injOn hinj_all).symm
      _ ≤ (Finset.Icc 1 M).card := Finset.card_le_card hmaps_all
      _ = M := by simp
  have hsum_gt : T * M < ∑ t ∈ Finset.range T, (2 * R * (Pset t).card) := by
    have h1 : ∑ _t ∈ Finset.range T, M < ∑ t ∈ Finset.range T, (2 * R * (Pset t).card) := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact Finset.nonempty_range_iff.mpr (by omega)
      · intro t ht
        rw [Finset.mem_range] at ht
        exact hP_lb t ht
    simpa [Finset.sum_const] using h1
  rw [← Finset.mul_sum] at hsum_gt
  have hle : 2 * R * (∑ t ∈ Finset.range T, (Pset t).card) ≤ T * M := by
    have hT_def : T = 2 * R := rfl
    rw [hT_def]
    exact Nat.mul_le_mul_left (2 * R) hsum_le_M
  omega

/-- Suppose $A$ is an infinite set such that all finite sums of consecutive terms of $A$ are distinct.
Then $A$ has lower density 0. -/
theorem erdos_357.variants.infinite_set_lower_density (A : ℕ → ℕ) (hA : StrictMono A)
    (hA : HasDistinctSums A) : (Set.range A).lowerDensity = 0 := by
  have hnonneg : 0 ≤ (Set.range A).lowerDensity := lowerDensity_nonneg_nat (Set.range A)
  by_contra hne
  have hpos : 0 < (Set.range A).lowerDensity := lt_of_le_of_ne hnonneg (Ne.symm hne)
  obtain ⟨C, hC, hquad⟩ := exists_quadratic_prefix_bound A ‹StrictMono A› hpos
  exact sidon_no_quadratic_growth (prefixSum A)
    (prefixSum_strictMono A ‹StrictMono A› hA)
    (fun h1 h2 heq ↦ prefixSum_distinct_diffs A hA h1 h2 heq)
    C hC hquad

end Erdos357
