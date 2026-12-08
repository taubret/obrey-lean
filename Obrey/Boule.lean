import Mathlib

/-- L'espace à 3 dimensions, avec sa distance usuelle -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Une rotation conserve la distance à l'origine -/
example (Q : E ≃ₗᵢ[ℝ] E) (x : E) : ‖Q x‖ = ‖x‖ := by
  exact Q.norm_map x

/-- Donc : si un point est dans la boule de rayon R,
    son image par rotation y est aussi -/
example (Q : E ≃ₗᵢ[ℝ] E) (x : E) (R : ℝ) (h : ‖x‖ ≤ R) :
    Q x ∈ Metric.closedBall (0 : E) R := by
  rw [mem_closedBall_zero_iff, Q.norm_map]
  exact h
/-- Théorème de la boule : si une courbe continue part de l'origine,
    atteint la distance R et ne la dépasse jamais, alors la réunion
    de toutes ses copies tournées est exactement la boule de rayon R. -/
theorem union_copies_boule (γ : ℝ → E) (a b R : ℝ) (hab : a ≤ b)
    (hγ : ContinuousOn γ (Set.Icc a b))
    (ha : γ a = 0) (hb : ‖γ b‖ = R)
    (hR : ∀ u ∈ Set.Icc a b, ‖γ u‖ ≤ R) :
    (⋃ Q : E ≃ₗᵢ[ℝ] E, Q '' (γ '' Set.Icc a b))
      = Metric.closedBall (0 : E) R := by
  ext p
  rw [Set.mem_iUnion, mem_closedBall_zero_iff]
  constructor
  · -- Sens 1 : chaque copie tournée reste dans la boule
    rintro ⟨Q, x, ⟨u, hu, rfl⟩, rfl⟩
    rw [Q.norm_map]
    exact hR u hu
  · -- Sens 2 : chaque point de la boule est atteint
    intro hp
    -- valeurs intermédiaires sur u ↦ ‖γ u‖
    have hcont : ContinuousOn (fun u => ‖γ u‖) (Set.Icc a b) := hγ.norm
    have hmem : ‖p‖ ∈ Set.Icc ‖γ a‖ ‖γ b‖ := by
      rw [ha, norm_zero, hb]
      exact ⟨norm_nonneg p, hp⟩
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hab hcont hmem
    -- une réflexion envoie γ u sur p, car ils ont la même norme
    refine ⟨(Submodule.span ℝ {γ u - p})ᗮ.reflection, γ u, ⟨u, hu, rfl⟩, ?_⟩
    exact Submodule.reflection_sub hu'
