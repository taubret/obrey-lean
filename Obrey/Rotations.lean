/-
Copyright (c) 2026 Titouan Aubret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Titouan Aubret
-/
import Mathlib

/-!
# Le théorème de la boule avec les seules rotations

Le fichier `Obrey/Boule.lean` montre que les copies d'une courbe par **toutes** les
isométries linéaires remplissent la boule fermée. La preuve utilisait une réflexion,
qui renverse l'orientation (un miroir).

On montre ici que les **rotations** suffisent : les isométries linéaires de
déterminant `1`, c'est-à-dire le groupe `SO(3)`.

## Résultats principaux

* `exists_rotation_eq` : deux vecteurs de même norme sont échangés par une rotation.
* `union_rotations_boule` : la réunion des copies d'une courbe par les seules
  rotations est la boule fermée de rayon `R`.

## Idée de la preuve

Une réflexion de plan envoie `x` sur `p`, mais son déterminant vaut `-1`.
On la compose avec une seconde réflexion, par rapport à un plan qui contient `p`.
Celle-ci laisse `p` en place, et le produit des déterminants vaut `(-1) × (-1) = 1`.
Un tel plan existe car l'espace est de dimension 3 : les vecteurs orthogonaux à `p`
forment un plan, donc ils ne sont pas tous nuls.
-/

open Module

namespace ObreyRotations

/-- L'espace euclidien de dimension 3. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Une rotation est une isométrie linéaire de déterminant `1`. -/
def EstRotation (Q : E ≃ₗᵢ[ℝ] E) : Prop :=
  LinearMap.det Q.toLinearMap = 1

/-- Le déterminant d'une composée est le produit des déterminants. -/
lemma det_trans (Q R : E ≃ₗᵢ[ℝ] E) :
    LinearMap.det (Q.trans R).toLinearMap
      = LinearMap.det R.toLinearMap * LinearMap.det Q.toLinearMap := by
  have h : (Q.trans R).toLinearMap = R.toLinearMap ∘ₗ Q.toLinearMap :=
    LinearMap.ext fun _ => rfl
  rw [h, LinearMap.det_comp]

/-- La réflexion par rapport au plan orthogonal à un vecteur non nul `v`
a pour déterminant `-1`. -/
lemma det_reflexion_plan {v : E} (hv : v ≠ 0) :
    LinearMap.det (Submodule.span ℝ {v})ᗮ.reflection.toLinearMap = -1 := by
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hv, pow_one]

/-- Deux vecteurs de même norme sont envoyés l'un sur l'autre par une rotation. -/
theorem exists_rotation_eq {x p : E} (h : ‖x‖ = ‖p‖) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, EstRotation Q ∧ Q x = p := by
  by_cases hxp : x = p
  · -- Cas trivial : l'identité convient.
    refine ⟨LinearIsometryEquiv.refl ℝ E, ?_, hxp⟩
    change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1
    exact LinearMap.det_id
  · -- `p` n'est pas nul : sinon `x` serait nul aussi, et `x = p`.
    have hp0 : p ≠ 0 := by
      intro hp0
      apply hxp
      rw [hp0, norm_zero, norm_eq_zero] at h
      rw [h, hp0]
    -- Les vecteurs orthogonaux à `p` forment un plan, qui n'est pas réduit à zéro.
    have hK : (Submodule.span ℝ {p})ᗮ ≠ ⊥ := by
      intro hbot
      have h3 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {p})
      rw [Submodule.finrank_eq_zero.mpr hbot, finrank_span_singleton hp0,
        finrank_euclideanSpace_fin] at h3
      omega
    obtain ⟨w, hwK, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    -- `p` est dans le plan orthogonal à `w` : la seconde réflexion le fixe.
    have hp : p ∈ (Submodule.span ℝ {w})ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hwK
    refine ⟨((Submodule.span ℝ {x - p})ᗮ.reflection).trans
      ((Submodule.span ℝ {w})ᗮ.reflection), ?_, ?_⟩
    · -- Déterminant : (-1) × (-1) = 1.
      unfold EstRotation
      rw [det_trans, det_reflexion_plan hw0, det_reflexion_plan (sub_ne_zero.mpr hxp)]
      norm_num
    · -- La première réflexion envoie `x` sur `p`, la seconde laisse `p` en place.
      rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_sub h,
        Submodule.reflection_mem_subspace_eq_self hp]

/-- **Théorème de la boule, version rotations.** Si une courbe continue part de
l'origine, atteint la distance `R` et ne la dépasse jamais, alors la réunion de ses
images par les seules rotations de l'espace est exactement la boule fermée de rayon `R`. -/
theorem union_rotations_boule (γ : ℝ → E) (a b R : ℝ) (hab : a ≤ b)
    (hγ : ContinuousOn γ (Set.Icc a b))
    (ha : γ a = 0) (hb : ‖γ b‖ = R)
    (hR : ∀ u ∈ Set.Icc a b, ‖γ u‖ ≤ R) :
    (⋃ Q : {Q : E ≃ₗᵢ[ℝ] E // EstRotation Q}, Q.val '' (γ '' Set.Icc a b))
      = Metric.closedBall (0 : E) R := by
  ext p
  rw [Set.mem_iUnion, mem_closedBall_zero_iff]
  constructor
  · -- Sens 1 : une rotation conserve la norme, chaque copie reste dans la boule.
    rintro ⟨⟨Q, _⟩, x, ⟨u, hu, rfl⟩, rfl⟩
    rw [Q.norm_map]
    exact hR u hu
  · -- Sens 2 : valeurs intermédiaires, puis une rotation envoie `γ u` sur `p`.
    intro hp
    have hcont : ContinuousOn (fun u => ‖γ u‖) (Set.Icc a b) := hγ.norm
    have hmem : ‖p‖ ∈ Set.Icc ‖γ a‖ ‖γ b‖ := by
      rw [ha, norm_zero, hb]
      exact ⟨norm_nonneg p, hp⟩
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hab hcont hmem
    obtain ⟨Q, hQ, hQu⟩ := exists_rotation_eq hu'
    exact ⟨⟨Q, hQ⟩, γ u, ⟨u, hu, rfl⟩, hQu⟩

end ObreyRotations
