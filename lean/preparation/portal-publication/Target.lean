import Mathlib

def wishpool_target_prop : Prop := open scoped ComplexOrder in by
  classical
  exact
    let BipMat : ℕ → ℕ → Type := fun a b =>
      Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ
    let Measure : Type := (a b : ℕ) → BipMat a b → ℝ
    let density : ∀ {a b : ℕ}, BipMat a b → Prop :=
      fun {a b} X => Matrix.PosSemidef X ∧ Matrix.trace X = 1
    let separable : ∀ {a b : ℕ}, BipMat a b → Prop :=
      fun {a b} X =>
        ∃ (m : ℕ) (p : Fin m → ℝ)
          (A : Fin m → Matrix (Fin a) (Fin a) ℂ)
          (B : Fin m → Matrix (Fin b) (Fin b) ℂ),
          (∀ k, 0 ≤ p k) ∧ Finset.univ.sum p = 1 ∧
          (∀ k, Matrix.PosSemidef (A k) ∧ Matrix.trace (A k) = 1 ∧
            Matrix.PosSemidef (B k) ∧ Matrix.trace (B k) = 1) ∧
          X = Finset.univ.sum (fun k =>
            (show BipMat a b from fun i j =>
              (p k : ℂ) * A k i.1 j.1 * B k i.2 j.2))

    let localComplete : ∀ {input output r : ℕ},
        (Fin r → Matrix (Fin output) (Fin input) ℂ) → Prop :=
      fun {input output r} K =>
        Finset.univ.sum (fun k => Matrix.conjTranspose (K k) * K k) = 1
    let applySingle : ∀ {a b c d : ℕ},
        Matrix (Fin c × Fin d) (Fin a × Fin b) ℂ → BipMat a b → BipMat c d :=
      fun {a b c d} L X => L * X * Matrix.conjTranspose L
    let alice : ∀ {a b c : ℕ},
        Matrix (Fin c) (Fin a) ℂ → BipMat a b → BipMat c b :=
      fun {a b c} K X => applySingle
        (fun (i : Fin c × Fin b) (j : Fin a × Fin b) =>
          if i.2 = j.2 then K i.1 j.1 else 0) X
    let bob : ∀ {a b d : ℕ},
        Matrix (Fin d) (Fin b) ℂ → BipMat a b → BipMat a d :=
      fun {a b d} K X => applySingle
        (fun (i : Fin a × Fin d) (j : Fin a × Fin b) =>
          if i.1 = j.1 then K i.2 j.2 else 0) X

    -- The least relation closed under termination and refinement by either party.
    -- Branch traces carry the probabilities and summing forgets the classical outcomes.
    let locc : ∀ {a b c d : ℕ}, BipMat a b → BipMat c d → Prop :=
      fun {a b c d} X Y =>
        ∀ (P : ∀ {u v : ℕ}, BipMat u v → BipMat c d → Prop),
          (∀ Z : BipMat c d, P Z Z) →
          (∀ (u v uOut r : ℕ)
            (K : Fin r → Matrix (Fin uOut) (Fin u) ℂ)
            (Z : BipMat u v) (child : Fin r → BipMat c d),
            localComplete K → (∀ k, P (alice (K k) Z) (child k)) →
            P Z (Finset.univ.sum child)) →
          (∀ (u v vOut r : ℕ)
            (K : Fin r → Matrix (Fin vOut) (Fin v) ℂ)
            (Z : BipMat u v) (child : Fin r → BipMat c d),
            localComplete K → (∀ k, P (bob (K k) Z) (child k)) →
            P Z (Finset.univ.sum child)) →
          P X Y
    let isMonotone : Measure → Prop :=
      fun E =>
        (∀ (a b : ℕ) (X : BipMat a b), density X → 0 ≤ E a b X) ∧
        (∀ (a b : ℕ) (X : BipMat a b), density X → separable X → E a b X = 0) ∧
        (∀ (a b c d : ℕ) (X : BipMat a b) (Y : BipMat c d),
          density X → locc X Y → E c d Y ≤ E a b X)

    let extendKraus : ∀ {a b : ℕ} (x y : ℕ),
        BipMat a b → BipMat (a * x) (b * y) :=
      fun {a b} x y K i j =>
        let iA : Fin a × Fin x := finProdFinEquiv.symm i.1
        let jA : Fin a × Fin x := finProdFinEquiv.symm j.1
        let iB : Fin b × Fin y := finProdFinEquiv.symm i.2
        let jB : Fin b × Fin y := finProdFinEquiv.symm j.2
        if iA.2 = jA.2 ∧ iB.2 = jB.2 then K (iA.1, iB.1) (jA.1, jB.1) else 0
    let runChannel : ∀ {a b r : ℕ} (x y : ℕ),
        (Fin r → BipMat a b) → BipMat (a * x) (b * y) → BipMat (a * x) (b * y) :=
      fun {a b r} x y K X =>
        Finset.univ.sum (fun k => applySingle (extendKraus x y (K k)) X)
    let unassisted : ∀ {a b r : ℕ}, Measure → (Fin r → BipMat a b) → EReal :=
      fun {a b r} E K =>
        sSup {v : EReal | ∃ (x y : ℕ) (X : BipMat (a * x) (b * y)),
          0 < x ∧ 0 < y ∧ density X ∧ separable X ∧
          v = (E (a * x) (b * y) (runChannel x y K X) : EReal)}
    let assisted : ∀ {a b r : ℕ}, Measure → (Fin r → BipMat a b) → EReal :=
      fun {a b r} E K =>
        sSup {v : EReal | ∃ (x y : ℕ) (X : BipMat (a * x) (b * y)),
          0 < x ∧ 0 < y ∧ density X ∧
          v = ((E (a * x) (b * y) (runChannel x y K X) - E (a * x) (b * y) X : ℝ) :
            EReal)}

    ∀ E : Measure, isMonotone E →
      ∃ g : ℝ → ℝ, StrictMonoOn g (Set.Ici (0 : ℝ)) ∧ g 0 = 0 ∧
        let scaled : Measure := fun a b X => g (E a b X)
        isMonotone scaled ∧
        ∀ (a b r : ℕ) (K : Fin r → BipMat a b),
          0 < a → 0 < b →
          Finset.univ.sum (fun k => Matrix.conjTranspose (K k) * K k) = 1 →
          assisted scaled K = unassisted scaled K
