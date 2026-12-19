import RankTwoCone

open scoped BigOperators

namespace Campbell

private theorem pivot_sum_zero {ι κ : Type*} [Fintype κ] (ψ : ι → ℂ) (v : κ → ι → ℂ)
    (h : ∀ i j, ψ i * star (ψ j) = ∑ k, v k i * star (v k j)) (p i : ι) :
    ∑ k, Complex.normSq (ψ p * v k i - ψ i * v k p) = 0 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_zero, ← Complex.mul_conj]
  change
    (∑ k, (ψ p * v k i - ψ i * v k p) * star (ψ p * v k i - ψ i * v k p)) = 0
  calc
    _ = (ψ p * star (ψ p)) * (∑ k, v k i * star (v k i)) -
          (ψ p * star (ψ i)) * (∑ k, v k i * star (v k p)) -
          (ψ i * star (ψ p)) * (∑ k, v k p * star (v k i)) +
          (ψ i * star (ψ i)) * (∑ k, v k p * star (v k p)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [star_sub, star_mul]
      ring
    _ = 0 := by
      rw [← h i i, ← h i p, ← h p i, ← h p p]
      ring

/-- A finite decomposition of a nonzero pure-state projector has a nonzero component
proportional to its defining vector. -/
private theorem exists_proportional_in_projector_sum {ι κ : Type*} [Fintype κ]
    (ψ : ι → ℂ) (v : κ → ι → ℂ)
    (h : ∀ i j, ψ i * star (ψ j) = ∑ k, v k i * star (v k j))
    (p : ι) (hp : ψ p ≠ 0) : ∃ k c, c ≠ 0 ∧ ∀ i, v k i = c * ψ i := by
  have hnonzero : ∃ k, v k p ≠ 0 := by
    by_contra! hz
    have ht := h p p
    simp only [hz, zero_mul, Finset.sum_const_zero] at ht
    exact (mul_ne_zero hp (by simpa using hp)) ht
  obtain ⟨k, hk⟩ := hnonzero
  refine ⟨k, v k p / ψ p, div_ne_zero hk hp, ?_⟩
  intro i
  have hz :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _) |>.mp
      (pivot_sum_zero ψ v h p i)) k (Finset.mem_univ k)
  have hacross := sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hp).2
  linear_combination hacross

private theorem diagonal_coefficient_not_factor_two (c : ℂ) (hc : c ≠ 0) :
    ¬ ∃ (p q : Fin 2 → Fin 4 → ℂ), ∀ i j : Fin 4,
      (if i = j then c else 0) = ∑ k, p k i * q k j := by
  classical
  rintro ⟨p, q, hpq⟩
  let L : Matrix (Fin 4) (Fin 2) ℂ := fun i k => p k i
  let R : Matrix (Fin 2) (Fin 4) ℂ := fun k j => q k j
  have hmatrix : Matrix.diagonal (fun _ : Fin 4 => c) = L * R := by
    ext i j
    simpa only [Matrix.diagonal_apply, Matrix.mul_apply] using hpq i j
  have hupper : (L * R).rank ≤ 2 :=
    (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_width L)
  have hfull : (Matrix.diagonal (fun _ : Fin 4 => c)).rank = 4 := by
    rw [Matrix.rank_diagonal]
    simp [hc]
  rw [← hmatrix, hfull] at hupper
  omega

/-- A nonzero projector in the Schmidt-number-two cone has a vector of Schmidt rank at most two. -/
theorem rankTwoVector_of_rankTwoCone_projector {a b : ℕ} {ψ : Fin a × Fin b → ℂ}
    {i : Fin a × Fin b} (hi : ψ i ≠ 0) (h : rankTwoCone (projector ψ)) :
    rankTwoVector ψ := by
  obtain ⟨m, v, hv, hsum⟩ := h
  have hentry (i j : Fin a × Fin b) :
      ψ i * star (ψ j) = ∑ k, v k i * star (v k j) := by
    simpa only [Matrix.sum_apply, projector] using congrArg (fun X : BipMat a b => X i j) hsum
  obtain ⟨k, c, hc, hscale⟩ := exists_proportional_in_projector_sum ψ v hentry i hi
  obtain ⟨p, q, hpq⟩ := hv k
  refine ⟨fun j x => c⁻¹ * p j x, q, ?_⟩
  intro j
  calc
    ψ j = c⁻¹ * v k j := by rw [hscale, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    _ = ∑ l, (c⁻¹ * p l j.1) * q l j.2 := by
      rw [hpq j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => (mul_assoc _ _ _).symm

theorem not_rankTwoVector_diagonal_four (c : ℂ) (hc : c ≠ 0) :
    ¬ rankTwoVector (fun i : Fin 4 × Fin 4 => if i.1 = i.2 then c else 0) := by
  rintro ⟨p, q, hpq⟩
  exact diagonal_coefficient_not_factor_two c hc ⟨p, q, fun i j => hpq (i, j)⟩

end Campbell
