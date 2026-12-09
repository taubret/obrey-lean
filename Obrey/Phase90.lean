/-
Copyright (c) 2026 Titouan Aubret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Titouan Aubret
-/
import Mathlib

/-!
# Boule pulsante à phase 90° : le seuil `ρ = 2`

Dossier Obrey, note « Boule pulsante : seuils et démonstrations », sections 7 et 9.
On prend `A = 1`. Le centre parcourt le huit `c(u) = (sin u, sin u cos u)` et le rayon
vaut `ρ (1 - sin u) / 2` à phase `+π/2`. Le rayon ne dépend donc que de l'abscisse `x`
du centre : il vaut `ρ (1 - x) / 2`. Il est maximal à la pointe gauche et nul à la
pointe droite.

Comme dans `Obrey/Seuil.lean`, le huit est l'ensemble `y² = x² (1 - x²)` et les deux
lobes forment l'ensemble `b² ≤ a² (1 - a²)`.

## Résultat principal

* `seuil_phase90` : les disques de rayon `ρ (1 - x) / 2` centrés aux points `(x, y)`
  du huit recouvrent les deux lobes **si et seulement si** `ρ ≥ 2`.

## Idée de la preuve

* Suffisance : au croisement `(0, 0)`, le rayon vaut `ρ / 2 ≥ 1`. Or tout point des
  lobes est à distance au plus `1` de l'origine.
* Nécessité : pour `ρ < 2`, le point `(1 - δ, 0)` du lobe droit, avec `δ = (2 - ρ) / 16`,
  n'est couvert par aucun disque. Près de la pointe droite, les disques sont trop petits.
  Plus loin, ils sont trop éloignés.
  La note utilise `δ = (1 - k) / (8 (1 + k²))` avec `k = ρ / 2` ; la valeur plus simple
  `δ = (1 - k) / 8` suffit.

## Ce qui n'est pas formalisé ici

Le premier seuil `r∗ ≃ 0,5196` (fermeture du lobe gauche, racine d'un polynôme de degré 5)
et le comptage des ouvertures.
-/

namespace ObreyPhase90

/-- Pour `0 ≤ ρ < 2`, le point `(1 - δ, 0)` avec `δ = (2 - ρ)/16` est strictement hors
du disque centré en tout point `(x, y)` du huit. -/
theorem point_libre (ρ x y : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < 2)
    (hy : y ^ 2 = x ^ 2 * (1 - x ^ 2)) :
    (ρ * (1 - x) / 2) ^ 2 < (x - (1 - (2 - ρ) / 16)) ^ 2 + y ^ 2 := by
  -- Sur le huit, `-1 ≤ x ≤ 1`.
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  have hx1 : x ≤ 1 := by nlinarith
  have hq : 0 ≤ x ^ 2 * (1 - x ^ 2) := by rw [← hy]; exact sq_nonneg y
  rw [hy]
  rcases le_or_gt (3 / 4) x with hx | hx
  · -- Près de la pointe droite : la hauteur du lobe compense la petite taille des disques.
    have h1 : 9 / 16 ≤ x ^ 2 := by nlinarith
    have h2 : 63 / 64 ≤ x ^ 2 * (1 + x) := by
      have := mul_le_mul h1 (show (7 : ℝ) / 4 ≤ 1 + x by linarith) (by norm_num) (sq_nonneg x)
      linarith
    have h3 : 63 / 64 * (1 - x) ≤ x ^ 2 * (1 - x ^ 2) := by
      have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 - x by linarith)
      nlinarith [this]
    have hk : (ρ / 2) ^ 2 ≤ 1 := by nlinarith
    have hd : 0 < (2 - ρ) / 16 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg (1 - x)), mul_pos hd hd,
      mul_nonneg (show (0 : ℝ) ≤ 1 / 8 - (2 - ρ) / 16 by linarith)
        (show (0 : ℝ) ≤ 1 - x by linarith)]
  · -- Loin de la pointe : le disque est trop éloigné.
    have h1 : 0 < (1 - ρ / 2) * (1 - x) - (2 - ρ) / 16 := by
      nlinarith [mul_pos (show (0 : ℝ) < 1 - ρ / 2 by linarith)
        (show (0 : ℝ) < 1 - x - 1 / 4 by linarith)]
    have h2 : 0 < (1 + ρ / 2) * (1 - x) - (2 - ρ) / 16 := by
      nlinarith [mul_nonneg hρ0 (show (0 : ℝ) ≤ 1 - x by linarith)]
    nlinarith [mul_pos h1 h2]

/-- **Seuil de phase 90°.** Les disques de rayon `ρ (1 - x)/2` centrés aux points `(x, y)`
du huit recouvrent les deux lobes si et seulement si `ρ ≥ 2`. Le point témoin de la
nécessité est dans le lobe droit : c'est ce lobe qui se ferme en dernier. -/
theorem seuil_phase90 (ρ : ℝ) (hρ0 : 0 ≤ ρ) :
    (∀ a b : ℝ, b ^ 2 ≤ a ^ 2 * (1 - a ^ 2) →
      ∃ x y : ℝ, y ^ 2 = x ^ 2 * (1 - x ^ 2) ∧
        (x - a) ^ 2 + (y - b) ^ 2 ≤ (ρ * (1 - x) / 2) ^ 2)
    ↔ 2 ≤ ρ := by
  constructor
  · -- Nécessité.
    intro H
    by_contra hlt
    push_neg at hlt
    have hm : 0 ≤ 1 - (1 - (2 - ρ) / 16) ^ 2 := by nlinarith
    obtain ⟨x, y, hy, hd⟩ := H (1 - (2 - ρ) / 16) 0
      (by nlinarith [mul_nonneg (sq_nonneg (1 - (2 - ρ) / 16)) hm])
    have := point_libre ρ x y hρ0 hlt hy
    nlinarith
  · -- Suffisance : le disque centré au croisement suffit.
    intro hρ a b hb
    refine ⟨0, 0, by norm_num, ?_⟩
    have hR : 1 ≤ (ρ * (1 - 0) / 2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (a ^ 2 - 1)]

end ObreyPhase90
