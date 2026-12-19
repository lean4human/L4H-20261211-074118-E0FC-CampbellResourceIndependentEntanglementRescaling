import ResetChannel
import RankTwoCone

open scoped BigOperators ComplexOrder

namespace Campbell

noncomputable section

theorem lifted_reset_action {x y : ℕ} (k : Fin 4)
    (v : Fin (2 * x) × Fin (2 * y) → ℂ) (i : Fin (2 * x) × Fin (2 * y)) :
    (extendKraus x y (resetKraus k)).mulVec v i =
      bell (splitIndex x y i).1 *
        v ((splitIndex x y).symm (finProdFinEquiv.symm k, (splitIndex x y i).2)) := by
  classical
  simp only [Matrix.mulVec, dotProduct, lifted_reset_entry,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem reset_product_rank_two {x y : ℕ} (k : Fin 4)
    (u : Fin (2 * x) → ℂ) (v : Fin (2 * y) → ℂ) :
    rankTwoVector ((extendKraus x y (resetKraus k)).mulVec (fun i => u i.1 * v i.2)) := by
  classical
  let xl (i : Fin (2 * x)) := (finProdFinEquiv (m := 2) (n := x)).symm i
  let yl (j : Fin (2 * y)) := (finProdFinEquiv (m := 2) (n := y)).symm j
  let q : Fin 2 × Fin 2 := finProdFinEquiv.symm k
  refine ⟨fun t i => if (xl i).1 = t then bellAmplitude * u (finProdFinEquiv (q.1, (xl i).2)) else 0,
    fun t j => if (yl j).1 = t then v (finProdFinEquiv (q.2, (yl j).2)) else 0, ?_⟩
  intro i
  rw [lifted_reset_action]
  change (if (xl i.1).1 = (yl i.2).1 then bellAmplitude else 0) *
      (u (finProdFinEquiv (q.1, (xl i.1).2)) * v (finProdFinEquiv (q.2, (yl i.2).2))) = _
  simp [ite_mul, mul_ite, mul_assoc, eq_comm]

theorem run_reset_separable {x y : ℕ} {ρ : BipMat (2 * x) (2 * y)}
    (hρ : separable ρ) : rankTwoCone (runChannel x y resetKraus ρ) := by
  obtain ⟨m, u, v, rfl⟩ := separable_product_decomposition hρ
  unfold runChannel
  apply rankTwoCone_sum
  intro k
  simp only [applySingle, Matrix.mul_sum, Matrix.sum_mul]
  apply rankTwoCone_sum
  intro t
  change rankTwoCone (applySingle (extendKraus x y (resetKraus k))
    (projector (fun i => u t i.1 * v t i.2)))
  rw [applySingle_projector]
  exact rankTwoCone_projector (reset_product_rank_two k (u t) (v t))

end

end Campbell
