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
* `seuil_onze_vingt_septiemes` : **théorème complet**. Les disques de rayon constant `R`
  centrés sur le huit recouvrent les deux lobes si et seulement si `R ≥ 11/27`.

## Le huit et ses lobes

Le huit est l'ensemble des points `(x, y)` tels que `y² = x² (1 - x²)`.
Les deux lobes fermés forment l'ensemble des points `(a, b)` tels que `b² ≤ a² (1 - a²)`.
Ces deux équations suffisent : elles imposent d'elles-mêmes `-1 ≤ x ≤ 1`.

## Idée de la preuve de couverture

On remplace l'argument de convexité de la note par une preuve directe. Pour un point
`(a, b)` du lobe droit avec `b ≥ 0`, l'un de quatre points du huit est assez proche :
le point du bord à la verticale si `b ≥ 5/54`, sinon le croisement `(0, 0)`, la pointe
`(1, 0)` ou le point de contact `(1/3, 2√2/9)`, selon la position de `a`.
Le lobe gauche et les points avec `b < 0` s'en déduisent par symétrie.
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

/-- Tout point du huit est à distance au moins `11/27` du point `(16/27, 0)`. -/
theorem distance_au_huit (x y : ℝ) (hy : y ^ 2 = x ^ 2 * (1 - x ^ 2)) :
    (11 / 27 : ℝ) ^ 2 ≤ (x - 16 / 27) ^ 2 + y ^ 2 := by
  -- Sur le huit, `x² ≤ 1`, donc `-1 ≤ x ≤ 1`.
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  have hx1 : x ≤ 1 := by nlinarith
  have hx0 : -1 ≤ x := by nlinarith
  have hpos : 0 ≤ (1 - x) * (3 * x - 1) ^ 2 * (3 * x + 5) / 27 := by
    refine div_nonneg ?_ (by norm_num)
    exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  rw [hy]
  linarith [identite_seuil x]

/-- Couverture du lobe droit, moitié supérieure : si `R = 11/27`, tout point `(a, b)`
du lobe avec `b ≥ 0` est à distance au plus `11/27` d'un point du huit. -/
theorem couverture_haut (a b : ℝ) (h0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hb : b ^ 2 ≤ a ^ 2 * (1 - a ^ 2)) :
    ∃ x y : ℝ, y ^ 2 = x ^ 2 * (1 - x ^ 2) ∧ (x - a) ^ 2 + (y - b) ^ 2 ≤ (11 / 27) ^ 2 := by
  -- Le point de contact a pour ordonnée `y0 = 2√2/9`, avec `y0² = 8/81` et `y0 ≥ 0,31`.
  obtain ⟨y0, hy0sq, hy0⟩ : ∃ y0 : ℝ, y0 ^ 2 = 8 / 81 ∧ 31 / 100 ≤ y0 :=
    ⟨Real.sqrt (8 / 81), Real.sq_sqrt (by norm_num),
      by nlinarith [Real.sqrt_nonneg (8 / 81), Real.sq_sqrt (show (0 : ℝ) ≤ 8 / 81 by norm_num)]⟩
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
  rcases le_or_gt (5 / 54) b with hbig | hsmall
  · -- Cas 1 : `b ≥ 5/54`. Le point du bord à la verticale de `(a, b)` convient.
    have hq : 0 ≤ a ^ 2 * (1 - a ^ 2) := mul_nonneg (sq_nonneg a) (by linarith)
    obtain ⟨Y, hY2, hY0⟩ : ∃ Y : ℝ, Y ^ 2 = a ^ 2 * (1 - a ^ 2) ∧ 0 ≤ Y :=
      ⟨Real.sqrt _, Real.sq_sqrt hq, Real.sqrt_nonneg _⟩
    -- La hauteur du lobe ne dépasse jamais `1/2`.
    have hYle : Y ≤ 1 / 2 := by nlinarith [sq_nonneg (a ^ 2 - 1 / 2)]
    -- Le point `(a, b)` est sous le bord.
    have hbY : b ≤ Y := by nlinarith
    refine ⟨a, Y, hY2, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hbY) (show (0 : ℝ) ≤ 11 / 27 - (Y - b) by linarith)]
  · rcases le_or_gt a (2 / 27) with ha | ha
    · -- Cas 2 : `a ≤ 2/27`. Le croisement `(0, 0)` convient.
      refine ⟨0, 0, by norm_num, ?_⟩
      nlinarith [mul_nonneg h0 (show (0 : ℝ) ≤ 2 / 27 - a by linarith),
        mul_nonneg hb0 (show (0 : ℝ) ≤ 5 / 54 - b by linarith)]
    · rcases le_or_gt a (16 / 27) with ha' | ha'
      · -- Cas 3 : `2/27 < a ≤ 16/27`. Le point de contact `(1/3, y0)` convient.
        refine ⟨1 / 3, y0, by rw [hy0sq]; norm_num, ?_⟩
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 16 / 27 - a by linarith)
            (show (0 : ℝ) ≤ a - 2 / 27 by linarith),
          mul_nonneg hb0 (show (0 : ℝ) ≤ 2 * y0 - b by linarith)]
      · rcases le_or_gt (187 / 270) a with ha'' | ha''
        · -- Cas 4 : `a ≥ 187/270`. La pointe `(1, 0)` convient.
          refine ⟨1, 0, by norm_num, ?_⟩
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - a by nlinarith)
              (show (0 : ℝ) ≤ a - 187 / 270 by linarith),
            mul_nonneg hb0 (show (0 : ℝ) ≤ 5 / 54 - b by linarith)]
        · -- Cas 5 : `16/27 < a < 187/270`. La pointe ou le point de contact convient.
          by_cases hT : (1 - a) ^ 2 + b ^ 2 ≤ (11 / 27) ^ 2
          · exact ⟨1, 0, by norm_num, by nlinarith⟩
          · push_neg at hT
            refine ⟨1 / 3, y0, by rw [hy0sq]; norm_num, ?_⟩
            have hs : a - 16 / 27 ≤ 3 / 2 * b ^ 2 := by
              nlinarith [mul_nonneg (show (0 : ℝ) ≤ a - 16 / 27 by linarith)
                (show (0 : ℝ) ≤ 187 / 270 - a by linarith), sq_nonneg b]
            nlinarith [mul_nonneg (show (0 : ℝ) ≤ a - 16 / 27 by linarith)
                (show (0 : ℝ) ≤ 187 / 270 - a by linarith),
              mul_nonneg hb0 (show (0 : ℝ) ≤ y0 - 31 / 100 by linarith),
              mul_nonneg hb0 (show (0 : ℝ) ≤ 5 / 54 - b by linarith)]

/-- Couverture des deux lobes : tout point `(a, b)` avec `b² ≤ a² (1 - a²)` est à
distance au plus `11/27` d'un point du huit. -/
theorem couverture (a b : ℝ) (hb : b ^ 2 ≤ a ^ 2 * (1 - a ^ 2)) :
    ∃ x y : ℝ, y ^ 2 = x ^ 2 * (1 - x ^ 2) ∧ (x - a) ^ 2 + (y - b) ^ 2 ≤ (11 / 27) ^ 2 := by
  -- On se ramène à `a ≥ 0` et `b ≥ 0` par les symétries du huit.
  have key : ∀ a b : ℝ, 0 ≤ a → b ^ 2 ≤ a ^ 2 * (1 - a ^ 2) →
      ∃ x y : ℝ, y ^ 2 = x ^ 2 * (1 - x ^ 2) ∧
        (x - a) ^ 2 + (y - b) ^ 2 ≤ (11 / 27) ^ 2 := by
    intro a b h0 hb
    rcases le_total 0 b with hb0 | hb0
    · exact couverture_haut a b h0 hb0 hb
    · obtain ⟨x, y, hy, hd⟩ := couverture_haut a (-b) h0 (by linarith) (by rw [neg_sq]; exact hb)
      exact ⟨x, -y, by rw [neg_sq]; exact hy, by nlinarith⟩
  rcases le_total 0 a with h0 | h0
  · exact key a b h0 hb
  · obtain ⟨x, y, hy, hd⟩ := key (-a) b (by linarith) (by rw [neg_sq]; exact hb)
    exact ⟨-x, y, by rw [neg_sq]; exact hy, by nlinarith⟩

/-- **Seuil exact à rayon constant.** Les disques fermés de rayon `R` centrés sur les
points du huit recouvrent les deux lobes si et seulement si `R ≥ 11/27`. -/
theorem seuil_onze_vingt_septiemes (R : ℝ) (hR : 0 ≤ R) :
    (∀ a b : ℝ, b ^ 2 ≤ a ^ 2 * (1 - a ^ 2) →
      ∃ x y : ℝ, y ^ 2 = x ^ 2 * (1 - x ^ 2) ∧ (x - a) ^ 2 + (y - b) ^ 2 ≤ R ^ 2)
    ↔ 11 / 27 ≤ R := by
  constructor
  · -- Nécessité : le point `(16/27, 0)` du lobe droit n'est couvert que si `R ≥ 11/27`.
    intro h
    obtain ⟨x, y, hy, hd⟩ := h (16 / 27) 0 (by norm_num)
    have h1 := distance_au_huit x y hy
    nlinarith
  · -- Suffisance : la couverture à `11/27` reste vraie pour un rayon plus grand.
    intro hR' a b hb
    obtain ⟨x, y, hy, hd⟩ := couverture a b hb
    exact ⟨x, y, hy, by nlinarith⟩

end ObreySeuil
