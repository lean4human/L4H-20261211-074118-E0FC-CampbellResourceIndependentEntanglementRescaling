import Target
import ResetWitness

open scoped BigOperators ComplexOrder

open Campbell

private theorem reset_strict_gap (g : ℝ → ℝ)
    (hg : StrictMonoOn g (Set.Ici (0 : ℝ))) (hg0 : g 0 = 0) :
    let scaled : Measure := fun a b X => g (rankMonotone a b X)
    unassisted scaled resetKraus < assisted scaled resetKraus := by
  classical
  let scaled : Measure := fun a b X => g (rankMonotone a b X)
  have hpos : 0 < g 1 := by
    rw [← hg0]
    exact hg (by simp) (by norm_num) (by norm_num)
  have hun : unassisted scaled resetKraus ≤ 0 := by
    unfold unassisted
    apply sSup_le
    rintro v ⟨x, y, X, _, _, _, hX, rfl⟩
    have hR := run_reset_separable hX
    simp [scaled, rankMonotone, hR, hg0]
  have hass : (g 1 : EReal) ≤ assisted scaled resetKraus := by
    unfold assisted
    apply le_sSup
    refine ⟨2, 2, projector probeInitial, by decide, by decide, probeInitial_density, ?_⟩
    rw [run_reset_probe]
    simp [scaled, rankMonotone, rankTwoCone_projector probeInitial_rankTwo,
      probeOutput_not_in_cone, hg0]
  exact hun.trans_lt ((EReal.coe_pos.mpr hpos).trans_le hass)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  obtain ⟨g, hg, hg0, _, heq⟩ := h Campbell.rankMonotone Campbell.rankMonotone_isMonotone
  have contrary := heq 2 2 4 Campbell.resetKraus (by decide) (by decide) Campbell.resetKraus_complete
  exact (ne_of_lt (reset_strict_gap g hg hg0)) contrary.symm
