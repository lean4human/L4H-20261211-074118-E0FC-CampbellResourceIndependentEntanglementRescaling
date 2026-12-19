import Definitions

open scoped BigOperators ComplexOrder

namespace Campbell

noncomputable section

open Classical

def bellAmplitude : ℂ := (1 + Complex.I) / 2

theorem bellAmplitude_star_mul : star bellAmplitude * bellAmplitude = (1 / 2 : ℂ) := by
  apply Complex.ext <;> norm_num [bellAmplitude, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.normSq_apply]

def bell (i : Fin 2 × Fin 2) : ℂ :=
  if i.1 = i.2 then bellAmplitude else 0

theorem bell_normalized : (∑ i, star (bell i) * bell i) = 1 := by
  rw [Fintype.sum_prod_type]
  simp [bell, apply_ite star, ite_mul]
  change 2 * (star bellAmplitude * bellAmplitude) = 1
  rw [bellAmplitude_star_mul]
  norm_num

def resetKraus (k : Fin 4) : BipMat 2 2 :=
  fun i j => if j = (finProdFinEquiv (m := 2) (n := 2)).symm k then bell i else 0

theorem resetKraus_complete :
    (∑ k, Matrix.conjTranspose (resetKraus k) * resetKraus k) = 1 := by
  ext i j
  change (∑ k, (∑ z, star (resetKraus k z i) * resetKraus k z j)) =
    (1 : BipMat 2 2) i j
  have h (k : Fin 4) :
      (∑ z, star (resetKraus k z i) * resetKraus k z j) =
        if i = finProdFinEquiv.symm k ∧ j = finProdFinEquiv.symm k then 1 else 0 := by
    by_cases hi : i = finProdFinEquiv.symm k <;> by_cases hj : j = finProdFinEquiv.symm k
    all_goals simp [resetKraus, hi, hj]
    exact bell_normalized
  simp only [h, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp [show ∀ k : Fin 4, i = finProdFinEquiv.symm k ↔ k = finProdFinEquiv i by
      intro k
      rw [Equiv.eq_symm_apply]
      exact eq_comm]
  · have hne (k : Fin 4) : ¬ (i = finProdFinEquiv.symm k ∧ j = finProdFinEquiv.symm k) :=
      fun h => hij (h.1.trans h.2.symm)
    simp [hij, hne]

def splitIndex (x y : ℕ) :
    Fin (2 * x) × Fin (2 * y) ≃ (Fin 2 × Fin 2) × (Fin x × Fin y) :=
  (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
    (Equiv.prodProdProdComm (Fin 2) (Fin x) (Fin 2) (Fin y))

def ancState {x y : ℕ} (ρ : BipMat (2 * x) (2 * y)) : BipMat x y := fun s t =>
  ∑ k : Fin 4, ρ ((splitIndex x y).symm (finProdFinEquiv.symm k, s))
    ((splitIndex x y).symm (finProdFinEquiv.symm k, t))

theorem lifted_reset_entry {x y : ℕ} (k : Fin 4) (s t : Fin (2 * x) × Fin (2 * y)) :
    extendKraus x y (resetKraus k) s t =
      if t = (splitIndex x y).symm (finProdFinEquiv.symm k, (splitIndex x y s).2)
      then bell (splitIndex x y s).1 else 0 := by
  have ht :
      t = (splitIndex x y).symm (finProdFinEquiv.symm k, (splitIndex x y s).2) ↔
        (splitIndex x y t).1 = finProdFinEquiv.symm k ∧
        (splitIndex x y t).2 = (splitIndex x y s).2 := by
    rw [Equiv.eq_symm_apply, Prod.ext_iff]
  rw [if_congr ht rfl rfl]
  let si := (finProdFinEquiv (m := 2) (n := x)).symm s.1
  let sj := (finProdFinEquiv (m := 2) (n := y)).symm s.2
  let ti := (finProdFinEquiv (m := 2) (n := x)).symm t.1
  let tj := (finProdFinEquiv (m := 2) (n := y)).symm t.2
  change (if si.2 = ti.2 ∧ sj.2 = tj.2 then
      if (ti.1, tj.1) = finProdFinEquiv.symm k then bell (si.1, sj.1) else 0
    else 0) =
    (if (ti.1, tj.1) = finProdFinEquiv.symm k ∧ (ti.2, tj.2) = (si.2, sj.2)
      then bell (si.1, sj.1) else 0)
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all [eq_comm]

theorem run_reset_apply {x y : ℕ} (ρ : BipMat (2 * x) (2 * y))
    (i j : Fin (2 * x) × Fin (2 * y)) :
    runChannel x y resetKraus ρ i j =
      bell (splitIndex x y i).1 * ancState ρ (splitIndex x y i).2 (splitIndex x y j).2 *
        star (bell (splitIndex x y j).1) := by
  simp only [runChannel, Matrix.sum_apply, applySingle, Matrix.mul_apply,
    Matrix.conjTranspose_apply, lifted_reset_entry, apply_ite star, star_zero,
    ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ancState, Finset.mul_sum, Finset.sum_mul]

end

end Campbell
