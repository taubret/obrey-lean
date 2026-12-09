/-
Copyright (c) 2026 Titouan Aubret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Titouan Aubret
-/
import Mathlib

/-!
# Le seuil exact 11/27 à rayon constant

Dossier Obrey, note « Boule pulsante : seuils et démonstrations », section 5.
On prend `A = 1`. Le lobe droit du huit est la région `0 ≤ x ≤ 1`, `|y| ≤ x √(1 - x²)`.
Son bord vérifie donc `y² = x² (1 - x²)`.

## Résultats

* `identite_seuil` : l'identité polynomiale (12) de la note.
* `disque_dans_lobe` : tout point du bord est à distance au moins `11/27`
  du centre `(16/27, 0)`. Le disque inscrit de rayon `11/27` ne déborde donc pas.
* `contacts` : la distance vaut exactement `11/27` aux points `x = 1` et `x = 1/3`.
* `aucun_disque_plus_grand` : pour tout centre `(c, 0)` de l'axe avec `0 ≤ c ≤ 1`,
  un point du bord est à distance au plus `11/27`. Aucun disque centré sur l'axe
  ne peut avoir un rayon plus grand.

## Ce qui n'est pas formalisé ici

Le passage d'un disque quelconque à un disque centré sur l'axe (argument de convexité
et de symétrie de la note) et le lien avec la réunion des boules restent à formaliser.
-/

namespace ObreySeuil

/-- Identité (12) de la note : distance au carré au centre `(16/27, 0)`,
moins le rayon au carré, pour un point du bord du lobe. -/
theorem identite_seuil (x : ℝ) :
    (x - 16 / 27) ^ 2 + x ^ 2 * (1 - x ^ 2) - (11 / 27) ^ 2
      = (1 - x) * (3 * x - 1) ^ 2 * (3 * x + 5) / 27 := by
  ring

/-- Tout point du bord du lobe droit est à distance au moins `11/27`
du point `(16/27, 0)`. -/
theorem disque_dans_lobe (x y : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (hy : y ^ 2 = x ^ 2 * (1 - x ^ 2)) :
    (11 / 27 : ℝ) ^ 2 ≤ (x - 16 / 27) ^ 2 + y ^ 2 := by
  have h := identite_seuil x
  have hpos : 0 ≤ (1 - x) * (3 * x - 1) ^ 2 * (3 * x + 5) / 27 := by
    refine div_nonneg ?_ (by norm_num)
    exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  rw [hy]
  linarith

/-- Les deux contacts du disque inscrit : la pointe `(1, 0)` et le point
d'abscisse `1/3`, où `y² = 8/81`. -/
theorem contacts :
    ((1 : ℝ) - 16 / 27) ^ 2 + 0 ^ 2 = (11 / 27) ^ 2 ∧
      ((1 / 3 : ℝ) - 16 / 27) ^ 2 + 8 / 81 = (11 / 27) ^ 2 := by
  constructor <;> norm_num

/-- Aucun disque centré sur l'axe ne peut dépasser le rayon `11/27` :
pour tout centre `(c, 0)` avec `0 ≤ c ≤ 1`, un point du bord est à distance
au plus `11/27`. -/
theorem aucun_disque_plus_grand (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ y ^ 2 = x ^ 2 * (1 - x ^ 2) ∧
      (x - c) ^ 2 + y ^ 2 ≤ (11 / 27) ^ 2 := by
  rcases le_or_gt c (11 / 27) with h | h
  · -- Centre proche de l'origine : le croisement (0, 0) est assez près.
    refine ⟨0, 0, le_refl 0, by norm_num, by norm_num, ?_⟩
    nlinarith
  · rcases le_or_gt (16 / 27) c with h' | h'
    · -- Centre proche de la pointe : la pointe (1, 0) est assez près.
      refine ⟨1, 0, by norm_num, le_refl 1, by norm_num, ?_⟩
      nlinarith
    · -- Entre les deux : le point de contact d'abscisse 1/3 est assez près.
      refine ⟨1 / 3, Real.sqrt (8 / 81), by norm_num, by norm_num, ?_, ?_⟩
      · rw [Real.sq_sqrt (by norm_num)]
        norm_num
      · rw [Real.sq_sqrt (by norm_num)]
        nlinarith

end ObreySeuil
