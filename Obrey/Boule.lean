/-
Copyright (c) 2026 Titouan Aubret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Titouan Aubret
-/
import Mathlib

/-!
# Réunion des copies isométriques d'une courbe

Dans l'espace euclidien de dimension 3, on considère une courbe continue `γ`
définie sur `[a, b]`, qui part de l'origine, atteint la distance `R` et ne la
dépasse jamais. On montre que la réunion de ses images par toutes les isométries
linéaires de l'espace est exactement la boule fermée de rayon `R`.

C'est le résultat géométrique du dossier Obrey sur la courbe en huit :
toute courbe de ce type, par exemple le huit `u ↦ R (sin u, sin u cos u, 0)`,
engendre la boule.

## Résultat principal

* `union_copies_boule` : la réunion des copies est la boule fermée de rayon `R`.

## Idée de la preuve

* Une isométrie conserve la norme, donc chaque copie reste dans la boule.
* Pour un point `p` de la boule, le théorème des valeurs intermédiaires donne
  un paramètre `u` avec `‖γ u‖ = ‖p‖` ; une réflexion échange alors `γ u` et `p`.
-/

/-- L'espace euclidien de dimension 3. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Une isométrie linéaire conserve la distance à l'origine. -/
example (Q : E ≃ₗᵢ[ℝ] E) (x : E) : ‖Q x‖ = ‖x‖ := by
  exact Q.norm_map x

/-- L'image par une isométrie d'un point de la boule de rayon `R` reste dans cette boule. -/
example (Q : E ≃ₗᵢ[ℝ] E) (x : E) (R : ℝ) (h : ‖x‖ ≤ R) :
    Q x ∈ Metric.closedBall (0 : E) R := by
  rw [mem_closedBall_zero_iff, Q.norm_map]
  exact h

/-- **Théorème de la boule.** Si une courbe continue part de l'origine, atteint la
distance `R` et ne la dépasse jamais, alors la réunion de ses images par toutes les
isométries linéaires de l'espace est exactement la boule fermée de rayon `R`. -/
theorem union_copies_boule (γ : ℝ → E) (a b R : ℝ) (hab : a ≤ b)
    (hγ : ContinuousOn γ (Set.Icc a b))
    (ha : γ a = 0) (hb : ‖γ b‖ = R)
    (hR : ∀ u ∈ Set.Icc a b, ‖γ u‖ ≤ R) :
    (⋃ Q : E ≃ₗᵢ[ℝ] E, Q '' (γ '' Set.Icc a b))
      = Metric.closedBall (0 : E) R := by
  ext p
  rw [Set.mem_iUnion, mem_closedBall_zero_iff]
  constructor
  · -- Sens 1 : chaque copie reste dans la boule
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
