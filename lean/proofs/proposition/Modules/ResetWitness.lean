import ResetRank
import RankTwoExclusion

open scoped BigOperators ComplexOrder

namespace Campbell

noncomputable section

open Classical

def probeInitial (i : Fin 4 × Fin 4) : ℂ :=
  if (splitIndex 2 2 i).1 = (0, 0) then bell (splitIndex 2 2 i).2 else 0

def probeOutput (i : Fin 4 × Fin 4) : ℂ :=
  bell (splitIndex 2 2 i).1 * bell (splitIndex 2 2 i).2

theorem probeInitial_density : density (projector probeInitial) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  change (∑ i, probeInitial i * star (probeInitial i)) = 1
  have hv : (∑ i, probeInitial i * star (probeInitial i)) =
      ∑ j : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
        (if j.1 = (0, 0) then bell j.2 else 0) *
          star (if j.1 = (0, 0) then bell j.2 else 0) :=
    Fintype.sum_equiv (splitIndex 2 2) _ _ (fun i => rfl)
  rw [hv, Fintype.sum_prod_type]
  have h (i : Fin 2 × Fin 2) :
      (∑ j : Fin 2 × Fin 2, (if i = (0, 0) then bell j else 0) *
        star (if i = (0, 0) then bell j else 0)) =
      if i = (0, 0) then (1 : ℂ) else 0 := by
    by_cases hi : i = (0, 0)
    · simpa only [hi, ite_true, mul_comm] using bell_normalized
    · simp [hi]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem probeInitial_rankTwo : rankTwoVector probeInitial := by
  let split : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv (m := 2) (n := 2)).symm
  refine ⟨fun t i => if (split i).1 = 0 ∧ (split i).2 = t then bellAmplitude else 0,
    fun t j => if (split j).1 = 0 ∧ (split j).2 = t then 1 else 0, ?_⟩
  intro i
  change (if ((split i.1).1, (split i.2).1) = (0, 0) then
    (if (split i.1).2 = (split i.2).2 then bellAmplitude else 0) else 0) = _
  by_cases hi : (split i.1).1 = 0 <;> by_cases hj : (split i.2).1 = 0
  all_goals simp_all [Prod.mk.injEq, mul_ite, eq_comm]

theorem probeOutput_diagonal (i : Fin 4 × Fin 4) :
    probeOutput i = if i.1 = i.2 then bellAmplitude * bellAmplitude else 0 := by
  let split : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv (m := 2) (n := 2)).symm
  have h : (split i.1).1 = (split i.2).1 ∧ (split i.1).2 = (split i.2).2 ↔ i.1 = i.2 := by
    rw [← Prod.ext_iff]
    exact split.injective.eq_iff
  change (if (split i.1).1 = (split i.2).1 then bellAmplitude else 0) *
    (if (split i.1).2 = (split i.2).2 then bellAmplitude else 0) = _
  by_cases h1 : (split i.1).1 = (split i.2).1 <;>
    by_cases h2 : (split i.1).2 = (split i.2).2 <;> simp_all

theorem bellAmplitude_ne_zero : bellAmplitude ≠ 0 := by
  intro h
  have z := bellAmplitude_star_mul
  rw [h, mul_zero] at z
  norm_num at z

theorem probeOutput_not_in_cone : ¬ rankTwoCone (projector probeOutput) := by
  intro h
  have hne : probeOutput (0, 0) ≠ 0 := by
    rw [probeOutput_diagonal]
    exact mul_ne_zero bellAmplitude_ne_zero bellAmplitude_ne_zero
  have hr := rankTwoVector_of_rankTwoCone_projector hne h
  apply not_rankTwoVector_diagonal_four _ (mul_ne_zero bellAmplitude_ne_zero bellAmplitude_ne_zero)
  exact (show probeOutput = _ from funext probeOutput_diagonal) ▸ hr

theorem run_reset_probe : runChannel 2 2 resetKraus (projector probeInitial) = projector probeOutput := by
  ext i j
  rw [run_reset_apply]
  have h (k : Fin 4) :
      (finProdFinEquiv (m := 2) (n := 2)).symm k = (0, 0) ↔
        k = (finProdFinEquiv (m := 2) (n := 2)) (0, 0) :=
    Equiv.symm_apply_eq _
  simp only [ancState, probeInitial, probeOutput, projector, Equiv.apply_symm_apply, h,
    apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_mul]
  ring

end

end Campbell
