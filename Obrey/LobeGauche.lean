/-
Copyright (c) 2026 Titouan Aubret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Titouan Aubret
-/
import Mathlib

/-!
# Phase 90° : le lobe gauche n'est pas comblé avant `r∗`

Dossier Obrey, note « Boule pulsante : seuils et démonstrations », section 8.
Mêmes conventions que `Obrey/Phase90.lean` : `A = 1`, le huit est `y² = x² (1 - x²)`
et le disque centré au point `(x, y)` du huit a pour rayon `ρ (1 - x) / 2`.

Le premier seuil `r∗ ≃ 0,519624` est une racine du polynôme
`P(r) = r⁵ + 2r⁴ + 180r³ - 792r² + 1040r - 352`. Le point de contact du lobe gauche
a pour abscisse `-v`, où `v ≃ 0,316239`.

## Résultats

* `existe_contact` : il existe `r` dans `(0,519 ; 0,520)` et `v > 0` qui vérifient les
  relations de contact (20) et (21) de la note.
* `contact_racine` : les relations (20) et (21) entraînent `P(r) = 0`. C'est le certificat
  d'élimination de la note : `Res = 64 (r - 2) P(r)`.
* `identite_contact` : l'identité (22) de la note.
* `seuil_lobe_gauche` : il existe une racine `r` de `P` dans `(0,519 ; 0,520)` telle que,
  pour tout `ρ < r`, le point `(r - 1, 0)` du lobe gauche n'est couvert par aucun disque.

## Ce qui n'est pas formalisé ici

La suffisance : pour `ρ ≥ r∗`, le lobe gauche est entièrement comblé. Le cas d'égalité
au point `(r∗ - 1, 0)` rend cette preuve beaucoup plus délicate.
-/

namespace ObreyLobeGauche

/-- Le polynôme dont `r∗` est racine. -/
def P (r : ℝ) : ℝ := r ^ 5 + 2 * r ^ 4 + 180 * r ^ 3 - 792 * r ^ 2 + 1040 * r - 352

/-- Les relations (20) et (21) entraînent `P(r) = 0`, dès que `r ≠ 2`. -/
theorem contact_racine (r v : ℝ) (h20 : r ^ 2 + 12 * v ^ 2 + 8 * v - 4 = 0)
    (h21 : 3 * r ^ 2 - 8 * r + 4 - 4 * v ^ 2 * (1 + 2 * v) = 0) (hr : r < 2) :
    P r = 0 := by
  -- On élimine `v` : la relation (21) se réduit à une équation du premier degré en `v`.
  have hL : (6 * r ^ 2 - 32) * v + (26 * r ^ 2 - 72 * r + 40) = 0 := by
    linear_combination 9 * h21 - (1 - 6 * v) * h20
  have hT : 36 * (r - 2) * P r = 0 := by
    unfold P
    linear_combination (6 * r ^ 2 - 32) ^ 2 * h20
      - (12 * ((6 * r ^ 2 - 32) * v + (26 * r ^ 2 - 72 * r + 40))
        - 24 * (26 * r ^ 2 - 72 * r + 40) + 8 * (6 * r ^ 2 - 32)) * hL
  have hne : (36 : ℝ) * (r - 2) ≠ 0 := by
    intro h
    have : r - 2 = 0 := by linarith
    linarith
  exact (mul_eq_zero.mp hT).resolve_left hne

/-- Existence d'un couple `(r, v)` qui vérifie les relations de contact. -/
theorem existe_contact : ∃ r v : ℝ, 519 / 1000 < r ∧ r < 520 / 1000 ∧ 0 < v ∧
    r ^ 2 + 12 * v ^ 2 + 8 * v - 4 = 0 ∧ 3 * r ^ 2 - 8 * r + 4 - 4 * v ^ 2 * (1 + 2 * v) = 0 := by
  -- `P` change de signe entre 0,519 et 0,520 : valeurs intermédiaires.
  have hcont : ContinuousOn P (Set.Icc (519 / 1000) (520 / 1000)) := by
    show ContinuousOn (fun r : ℝ => r ^ 5 + 2 * r ^ 4 + 180 * r ^ 3 - 792 * r ^ 2 + 1040 * r - 352) _
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Ioo (P (519 / 1000)) (P (520 / 1000)) := by
    refine Set.mem_Ioo.mpr ⟨?_, ?_⟩ <;> norm_num [P]
  obtain ⟨r, ⟨hr1, hr2⟩, hPr⟩ :=
    intermediate_value_Ioo (show (519 / 1000 : ℝ) ≤ 520 / 1000 by norm_num) hcont hmem
  -- On définit `v` par l'équation du premier degré, puis on retrouve (20) et (21).
  have hα : 6 * r ^ 2 - 32 < 0 := by nlinarith
  have hne : 6 * r ^ 2 - 32 ≠ 0 := hα.ne
  have hL : (6 * r ^ 2 - 32) * (-(26 * r ^ 2 - 72 * r + 40) / (6 * r ^ 2 - 32))
      + (26 * r ^ 2 - 72 * r + 40) = 0 := by
    rw [mul_div_cancel₀ _ hne]
    ring
  set v := -(26 * r ^ 2 - 72 * r + 40) / (6 * r ^ 2 - 32) with hv
  have hP : r ^ 5 + 2 * r ^ 4 + 180 * r ^ 3 - 792 * r ^ 2 + 1040 * r - 352 = 0 := hPr
  have hf : (6 * r ^ 2 - 32) ^ 2 * (r ^ 2 + 12 * v ^ 2 + 8 * v - 4) = 0 := by
    linear_combination (36 * (r - 2)) * hP
      + (12 * ((6 * r ^ 2 - 32) * v + (26 * r ^ 2 - 72 * r + 40))
        - 24 * (26 * r ^ 2 - 72 * r + 40) + 8 * (6 * r ^ 2 - 32)) * hL
  have h20 : r ^ 2 + 12 * v ^ 2 + 8 * v - 4 = 0 :=
    (mul_eq_zero.mp hf).resolve_left (pow_ne_zero 2 hne)
  have h21 : 3 * r ^ 2 - 8 * r + 4 - 4 * v ^ 2 * (1 + 2 * v) = 0 := by
    linear_combination (1 / 9) * hL + ((1 - 6 * v) / 9) * h20
  have hvpos : 0 < v := by
    rw [hv]
    exact div_pos_of_neg_of_neg (by nlinarith) hα
  exact ⟨r, v, hr1, hr2, hvpos, h20, h21⟩

/-- Identité (22) de la note. Pour un centre `(-q, ±q √(1 - q²))` du lobe gauche,
avec `s = 1 - r`. -/
theorem identite_contact (q r v : ℝ) (h20 : r ^ 2 + 12 * v ^ 2 + 8 * v - 4 = 0)
    (h21 : 3 * r ^ 2 - 8 * r + 4 - 4 * v ^ 2 * (1 + 2 * v) = 0) :
    4 * (((1 - r) - q) ^ 2 + q ^ 2 * (1 - q ^ 2)) - r ^ 2 * (1 + q) ^ 2
      = 4 * (1 - q) * (q - v) ^ 2 * (q + 1 + 2 * v) := by
  linear_combination (1 - q) * h21 + (q - q ^ 2) * h20

/-- Pour `ρ < r`, le point `(r - 1, 0)` est strictement hors du disque centré en tout
point du huit. -/
theorem point_libre_gauche (ρ r v x y : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < r) (hr : r < 2 / 3)
    (hv : 0 < v) (h20 : r ^ 2 + 12 * v ^ 2 + 8 * v - 4 = 0)
    (h21 : 3 * r ^ 2 - 8 * r + 4 - 4 * v ^ 2 * (1 + 2 * v) = 0)
    (hy : y ^ 2 = x ^ 2 * (1 - x ^ 2)) :
    (ρ * (1 - x) / 2) ^ 2 < (x - (r - 1)) ^ 2 + y ^ 2 := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  have hx1 : x ≤ 1 := by nlinarith
  have hx0 : -1 ≤ x := by nlinarith
  rcases le_total x 0 with hx | hx
  · -- Centre dans le lobe gauche : identité (22) avec `q = -x`.
    have key := identite_contact (-x) r v h20 h21
    have hR : 0 ≤ 4 * (1 - -x) * (-x - v) ^ 2 * (-x + 1 + 2 * v) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _))
        (by linarith)
    have hρr : ρ ^ 2 < r ^ 2 := by nlinarith
    have hpos : 0 < (1 - x) ^ 2 := by nlinarith
    have hlt : ρ ^ 2 * (1 - x) ^ 2 < r ^ 2 * (1 - x) ^ 2 := mul_lt_mul_of_pos_right hρr hpos
    nlinarith [key, hR, hlt, hy]
  · -- Centre dans le lobe droit : il est trop loin.
    have h0 : 0 ≤ ρ * (1 - x) / 2 := by
      have := mul_nonneg hρ0 (show (0 : ℝ) ≤ 1 - x by linarith)
      linarith
    have h1 : ρ * (1 - x) / 2 < x - (r - 1) := by
      nlinarith [mul_nonneg hρ0 hx]
    nlinarith [mul_self_lt_mul_self h0 h1, sq_nonneg y]

/-- **Le lobe gauche n'est pas comblé avant `r∗`.** Il existe une racine `r` de `P`
dans `(0,519 ; 0,520)` telle que, pour tout `0 ≤ ρ < r`, un point du lobe gauche
n'est couvert par aucun disque. -/
theorem seuil_lobe_gauche : ∃ r : ℝ, P r = 0 ∧ 519 / 1000 < r ∧ r < 520 / 1000 ∧
    ∀ ρ : ℝ, 0 ≤ ρ → ρ < r →
      ∃ a b : ℝ, a ≤ 0 ∧ b ^ 2 ≤ a ^ 2 * (1 - a ^ 2) ∧
        ∀ x y : ℝ, y ^ 2 = x ^ 2 * (1 - x ^ 2) →
          (ρ * (1 - x) / 2) ^ 2 < (x - a) ^ 2 + (y - b) ^ 2 := by
  obtain ⟨r, v, hr1, hr2, hv, h20, h21⟩ := existe_contact
  refine ⟨r, contact_racine r v h20 h21 (by linarith), hr1, hr2, fun ρ hρ0 hρ => ?_⟩
  have hm : 0 ≤ 1 - (r - 1) ^ 2 := by nlinarith
  refine ⟨r - 1, 0, by linarith,
    by nlinarith [mul_nonneg (sq_nonneg (r - 1)) hm], fun x y hy => ?_⟩
  have := point_libre_gauche ρ r v x y hρ0 hρ (by linarith) hv h20 h21 hy
  nlinarith [this]

end ObreyLobeGauche
