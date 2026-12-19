import Definitions

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Campbell

def rankTwoVector {a b : ℕ} (v : Fin a × Fin b → ℂ) : Prop :=
  ∃ (p : Fin 2 → Fin a → ℂ) (q : Fin 2 → Fin b → ℂ),
    ∀ i, v i = ∑ k, p k i.1 * q k i.2

def projector {a b : ℕ} (v : Fin a × Fin b → ℂ) : BipMat a b :=
  fun i j => v i * star (v j)

def rankTwoCone {a b : ℕ} (X : BipMat a b) : Prop :=
  ∃ (m : ℕ) (v : Fin m → Fin a × Fin b → ℂ),
    (∀ k, rankTwoVector (v k)) ∧ X = ∑ k, projector (v k)

noncomputable def rankMonotone : Measure := by
  classical
  exact fun _ _ X => if rankTwoCone X then 0 else 1

theorem rankTwoCone_sum {a b m : ℕ} (X : Fin m → BipMat a b)
    (h : ∀ k, rankTwoCone (X k)) : rankTwoCone (∑ k, X k) := by
  classical
  choose n v hr hv using h
  let I := Σ k : Fin m, Fin (n k)
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, fun j => v (e.symm j).1 (e.symm j).2, fun j => hr _ _, ?_⟩
  calc
    _ = ∑ k : Fin m, ∑ j : Fin (n k), projector (v k j) := by
      exact Finset.sum_congr rfl (fun k _ => hv k)
    _ = ∑ i : I, projector (v i.1 i.2) :=
      (Fintype.sum_sigma (fun i : I => projector (v i.1 i.2))).symm
    _ = _ := (e.symm.sum_comp (fun i => projector (v i.1 i.2))).symm

theorem rankTwoCone_projector {a b : ℕ} {v : Fin a × Fin b → ℂ}
    (hv : rankTwoVector v) : rankTwoCone (projector v) :=
  ⟨1, fun _ => v, fun _ => hv, by simp⟩

theorem applySingle_projector {a b c d : ℕ}
    (L : Matrix (Fin c × Fin d) (Fin a × Fin b) ℂ) (v : Fin a × Fin b → ℂ) :
    applySingle L (projector v) = projector (L *ᵥ v) := by
  change L * Matrix.vecMulVec v (star v) * Lᴴ = Matrix.vecMulVec (L *ᵥ v) (star (L *ᵥ v))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

private theorem cone_applySingle {a b c d : ℕ}
    (L : Matrix (Fin c × Fin d) (Fin a × Fin b) ℂ)
    (hL : ∀ v, rankTwoVector v → rankTwoVector (L *ᵥ v))
    {X : BipMat a b} (hX : rankTwoCone X) : rankTwoCone (applySingle L X) := by
  obtain ⟨m,v,hv,rfl⟩ := hX
  refine ⟨m, (fun k => L *ᵥ v k), fun k => hL _ (hv k), ?_⟩
  unfold applySingle
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => applySingle_projector L (v k)

theorem rankTwoCone_alice {a b c : ℕ} (K : Matrix (Fin c) (Fin a) ℂ)
    {X : BipMat a b} (hX : rankTwoCone X) : rankTwoCone (alice K X) := by
  let L : Matrix (Fin c × Fin b) (Fin a × Fin b) ℂ :=
    fun i j => if i.2 = j.2 then K i.1 j.1 else 0
  apply cone_applySingle L (fun v hv => ?_) hX
  obtain ⟨p,q,hv⟩ := hv
  refine ⟨fun k i => ∑ j, K i j * p k j, q, ?_⟩
  rintro ⟨i,j⟩
  change (∑ x : Fin a × Fin b, (if j = x.2 then K i x.1 else 0) * v x) = _
  rw [Fintype.sum_prod_type]
  simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hv,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem rankTwoCone_bob {a b d : ℕ} (K : Matrix (Fin d) (Fin b) ℂ)
    {X : BipMat a b} (hX : rankTwoCone X) : rankTwoCone (bob K X) := by
  let L : Matrix (Fin a × Fin d) (Fin a × Fin b) ℂ :=
    fun i j => if i.1 = j.1 then K i.2 j.2 else 0
  apply cone_applySingle L (fun v hv => ?_) hX
  obtain ⟨p,q,hv⟩ := hv
  refine ⟨p, fun k i => ∑ j, K i j * q k j, ?_⟩
  rintro ⟨i,j⟩
  change (∑ x : Fin a × Fin b, (if i = x.1 then K j x.2 else 0) * v x) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hv,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem rankTwoCone_locc {a b c d : ℕ} {X : BipMat a b} {Y : BipMat c d}
    (hXY : locc X Y) (hX : rankTwoCone X) : rankTwoCone Y := by
  apply hXY (fun {_ _} Z T => rankTwoCone Z → rankTwoCone T) _ _ _ hX
  · exact fun _ hZ => hZ
  · intro u v uOut r K Z child _ hchild hZ
    exact rankTwoCone_sum child (fun k => hchild k (rankTwoCone_alice (K k) hZ))
  · intro u v vOut r K Z child _ hchild hZ
    exact rankTwoCone_sum child (fun k => hchild k (rankTwoCone_bob (K k) hZ))

theorem rankTwoVector_product {a b : ℕ} (x : Fin a → ℂ) (y : Fin b → ℂ) :
    rankTwoVector (fun i => x i.1 * y i.2) := by
  refine ⟨![x, 0], ![y, 0], ?_⟩
  intro i
  simp [Fin.sum_univ_two]

private theorem psd_factor {a : ℕ} {A : Matrix (Fin a) (Fin a) ℂ}
    (hA : A.PosSemidef) : ∃ R : Matrix (Fin a) (Fin a) ℂ, A = R * Rᴴ := by
  let R := CFC.sqrt A
  have hR : R.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  refine ⟨R, ?_⟩
  rw [hR.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]

theorem scaled_psd_product_decomposition {a b : ℕ} {p : ℝ}
    (hp : 0 ≤ p) {A : Matrix (Fin a) (Fin a) ℂ} {B : Matrix (Fin b) (Fin b) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ (m : ℕ) (left : Fin m → Fin a → ℂ) (right : Fin m → Fin b → ℂ),
      (show BipMat a b from fun i j => (p : ℂ) * A i.1 j.1 * B i.2 j.2) =
        ∑ k, projector (fun i => left k i.1 * right k i.2) := by
  classical
  obtain ⟨R,rfl⟩ := psd_factor hA
  obtain ⟨S,rfl⟩ := psd_factor hB
  let s : ℂ := (Real.sqrt p : ℂ)
  let v (k : Fin a × Fin b) (i : Fin a × Fin b) := (s * R i.1 k.1) * S i.2 k.2
  let e := Fintype.equivFin (Fin a × Fin b)
  refine ⟨_, (fun k i => s * R i (e.symm k).1), (fun k i => S i (e.symm k).2), ?_⟩
  change _ = ∑ k, projector (v (e.symm k))
  rw [e.symm.sum_comp (fun k => projector (v k))]
  have hs : s * star s = (p : ℂ) := by
    simp only [s, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hp]
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  change (p : ℂ) * (∑ k, R i.1 k * star (R j.1 k)) * (∑ l, S i.2 l * star (S j.2 l)) =
    ∑ k, ∑ l, projector (v (k,l)) i j
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    simp only [projector, v, star_mul']
    rw [← hs]
    ring

theorem separable_product_decomposition {a b : ℕ} {X : BipMat a b}
    (hX : separable X) :
    ∃ (m : ℕ) (left : Fin m → Fin a → ℂ) (right : Fin m → Fin b → ℂ),
      X = ∑ k, projector (fun i => left k i.1 * right k i.2) := by
  classical
  obtain ⟨m,p,A,B,hp,_,hAB,rfl⟩ := hX
  choose n left right he using
    fun k => scaled_psd_product_decomposition (hp k) (hAB k).1 (hAB k).2.2.1
  let I := Σ k : Fin m, Fin (n k)
  let e := Fintype.equivFin I
  let term (k : I) := projector (fun i => left k.1 k.2 i.1 * right k.1 k.2 i.2)
  refine ⟨Fintype.card I, (fun j => left (e.symm j).1 (e.symm j).2),
    (fun j => right (e.symm j).1 (e.symm j).2), ?_⟩
  calc
    _ = ∑ k : Fin m, ∑ j : Fin (n k), term ⟨k,j⟩ :=
      Finset.sum_congr rfl fun k _ => he k
    _ = ∑ i : I, term i := (Fintype.sum_sigma term).symm
    _ = _ := (e.symm.sum_comp term).symm

theorem rankTwoCone_of_separable {a b : ℕ} {X : BipMat a b}
    (hX : separable X) : rankTwoCone X := by
  obtain ⟨m,left,right,h⟩ := separable_product_decomposition hX
  exact ⟨m, (fun k i => left k i.1 * right k i.2),
    fun k => rankTwoVector_product (left k) (right k), h⟩

theorem rankMonotone_isMonotone : isMonotone rankMonotone := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro a b X _
    unfold rankMonotone
    split <;> norm_num
  · intro a b X _ hX
    simp [rankMonotone, rankTwoCone_of_separable hX]
  · intro a b c d X Y _ hXY
    by_cases hX : rankTwoCone X
    · simp [rankMonotone, hX, rankTwoCone_locc hXY hX]
    · unfold rankMonotone
      by_cases hY : rankTwoCone Y <;> simp [hX,hY]

end Campbell
