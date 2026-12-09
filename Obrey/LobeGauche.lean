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

* `seuil_lobe_gauche_complet` : **théorème complet**. Pour tout `ρ ≥ 0`, les disques
  recouvrent le lobe gauche si et seulement si `ρ ≥ r∗`.

## Idée de la preuve de suffisance

La note passe par la convexité de la zone non couverte. Ici, on montre directement que,
au seuil `ρ = r∗`, tout point `(a, b)` du lobe gauche avec `b ≥ 0` est couvert par l'un de
quatre disques : celui du point du bord à la verticale (si `b ≥ 1/8`), celui du croisement
(si `a ≥ -31/200`), celui de la pointe gauche (à gauche du point critique) ou celui du
point de contact `(-v, w)` (à droite). Au point critique, les deux derniers disques se
touchent exactement.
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

/-! ## Suffisance : le lobe gauche est comblé dès `ρ ≥ r∗` -/

/-- Encadrement de `v` à partir de la relation (20). -/
theorem bornes_v (r v : ℝ) (hr1 : 519 / 1000 < r) (hr2 : r < 520 / 1000) (hv : 0 < v)
    (h20 : r ^ 2 + 12 * v ^ 2 + 8 * v - 4 = 0) :
    316 / 1000 < v ∧ v < 3163 / 10000 := by
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hr1) (sub_pos.mpr hr2)]
  · nlinarith [mul_pos (sub_pos.mpr hr1) (sub_pos.mpr hr1)]

/-! Petits lemmes : chacun n'a que les hypothèses dont il a besoin, pour que `nlinarith`
reste rapide. -/

/-- Si `b² ≤ Y²` et `Y ≥ 0`, alors `b ≤ Y`. -/
lemma racine_le (b Y : ℝ) (hY0 : 0 ≤ Y) (h : b ^ 2 ≤ Y ^ 2) : b ≤ Y := by
  nlinarith

/-- Un point d'un lobe vérifie `-1 ≤ a ≤ 1`. -/
lemma lobe_borne (a b : ℝ) (hb : b ^ 2 ≤ a ^ 2 * (1 - a ^ 2)) :
    a ^ 2 ≤ 1 ∧ -1 ≤ a ∧ a ≤ 1 := by
  have h : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
  exact ⟨h, by nlinarith, by nlinarith⟩

/-- La hauteur du lobe au-dessus de `a ≤ 0` est au plus `-a` et au plus `1/2`. -/
lemma bornes_hauteur (a Y : ℝ) (ha : a ≤ 0) (hY0 : 0 ≤ Y)
    (hY : Y ^ 2 = a ^ 2 * (1 - a ^ 2)) : Y ≤ -a ∧ Y ≤ 1 / 2 := by
  constructor
  · nlinarith [sq_nonneg (a ^ 2)]
  · nlinarith [sq_nonneg (a ^ 2 - 1 / 2)]

/-- Cas 1 : le disque centré au point du bord à la verticale. -/
lemma cas_verticale (r a b Y : ℝ) (hr1 : 519 / 1000 < r) (ha : a ≤ 0) (hbig : 1 / 8 ≤ b)
    (hb : b ^ 2 ≤ Y ^ 2) (hY0 : 0 ≤ Y) (hYa : Y ≤ -a) (hYd : Y ≤ 1 / 2) :
    (a - a) ^ 2 + (Y - b) ^ 2 ≤ (r * (1 - a) / 2) ^ 2 := by
  have hbY : b ≤ Y := racine_le b Y hY0 hb
  have hr1a : 519 / 1000 * (1 - a) ≤ r * (1 - a) :=
    mul_le_mul_of_nonneg_right hr1.le (by linarith)
  have hYR : Y - b ≤ r * (1 - a) / 2 := by
    rcases le_or_gt (-1 / 2) a with h | h <;> linarith
  have h0 : 0 ≤ Y - b := by linarith
  have := mul_self_le_mul_self h0 hYR
  linarith

/-- Cas 2 : le disque du croisement. -/
lemma cas_origine (r a b : ℝ) (hr1 : 519 / 1000 < r) (ha : a ≤ 0) (ha3 : -31 / 200 ≤ a)
    (hb0 : 0 ≤ b) (hsmall : b < 1 / 8) :
    (0 - a) ^ 2 + (0 - b) ^ 2 ≤ (r * (1 - 0) / 2) ^ 2 := by
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ -a by linarith) (show (0 : ℝ) ≤ a + 31 / 200 by linarith),
    mul_nonneg hb0 (show (0 : ℝ) ≤ 1 / 8 - b by linarith),
    mul_pos (sub_pos.mpr hr1) (sub_pos.mpr hr1)]

/-- Cas 3 : le disque de la pointe gauche, de rayon `r`. -/
lemma cas_pointe (r a b : ℝ) (ha1 : -1 ≤ a) (hb0 : 0 ≤ b) (hX : a + 1 - r ≤ -b) :
    (-1 - a) ^ 2 + (0 - b) ^ 2 ≤ (r * (1 - -1) / 2) ^ 2 := by
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ -(a + 1 - r) by linarith) (show (0 : ℝ) ≤ a + 1 by linarith),
    mul_nonneg (show (0 : ℝ) ≤ -(a + 1 - r) - b by linarith)
      (show (0 : ℝ) ≤ -(a + 1 - r) + b by linarith)]

/-- Cas 4 et 5 : le disque du point de contact `(-v, w)`. Son rayon au carré vaut
`(1 - r - v)² + w²` d'après la relation (22). -/
lemma cas_contact (r v w a b : ℝ) (hr1 : 519 / 1000 < r) (hr2 : r < 520 / 1000)
    (hv1 : 316 / 1000 < v) (hv2 : v < 3163 / 10000) (hw1 : 299 / 1000 < w)
    (hb0 : 0 ≤ b) (hsmall : b < 1 / 8) (ha3 : a < -31 / 200) (hX : -b < a + 1 - r) :
    (-v - a) ^ 2 + (w - b) ^ 2 ≤ (1 - r - v) ^ 2 + w ^ 2 := by
  rcases le_total 0 (a + 1 - r) with hX0 | hX0
  · nlinarith [mul_nonneg hX0 (show (0 : ℝ) ≤ 2 * (1 - r - v) - (a + 1 - r) by linarith),
      mul_nonneg hb0 (show (0 : ℝ) ≤ 2 * w - b by linarith)]
  · nlinarith [mul_nonneg hb0 (show (0 : ℝ) ≤ w - (1 - r - v) - b by linarith),
      mul_nonneg (show (0 : ℝ) ≤ a + 1 - r + b by linarith) (show (0 : ℝ) ≤ 1 - r - v by linarith),
      mul_nonneg (show (0 : ℝ) ≤ a + 1 - r + b by linarith)
        (show (0 : ℝ) ≤ b - (a + 1 - r) by linarith)]

/-- Couverture du lobe gauche, moitié supérieure, au seuil `ρ = r`. Pour un point `(a, b)`
du lobe gauche avec `b ≥ 0`, l'un de quatre disques convient : celui centré au point du bord
à la verticale, celui du croisement, celui de la pointe gauche ou celui du point de contact
`(-v, w)`. -/
theorem couverture_gauche_haut (r v w a b : ℝ) (hr1 : 519 / 1000 < r) (hr2 : r < 520 / 1000)
    (hv1 : 316 / 1000 < v) (hv2 : v < 3163 / 10000) (hw1 : 299 / 1000 < w)
    (hw2 : w ^ 2 = v ^ 2 * (1 - v ^ 2))
    (h20 : r ^ 2 + 12 * v ^ 2 + 8 * v - 4 = 0)
    (h21 : 3 * r ^ 2 - 8 * r + 4 - 4 * v ^ 2 * (1 + 2 * v) = 0)
    (ha : a ≤ 0) (hb0 : 0 ≤ b) (hb : b ^ 2 ≤ a ^ 2 * (1 - a ^ 2)) :
    ∃ x y : ℝ, y ^ 2 = x ^ 2 * (1 - x ^ 2) ∧
      (x - a) ^ 2 + (y - b) ^ 2 ≤ (r * (1 - x) / 2) ^ 2 := by
  -- Le disque de contact passe exactement par le point critique : relation (22) en `q = v`.
  have key := identite_contact v r v h20 h21
  have hE : (r * (1 - -v) / 2) ^ 2 = (1 - r - v) ^ 2 + w ^ 2 := by
    linear_combination (-1 / 4 : ℝ) * key - hw2
  obtain ⟨ha2, ha1, -⟩ := lobe_borne a b hb
  rcases le_or_gt (1 / 8) b with hbig | hsmall
  · -- Cas 1 : `b ≥ 1/8`.
    have hq : 0 ≤ a ^ 2 * (1 - a ^ 2) := mul_nonneg (sq_nonneg a) (by linarith)
    obtain ⟨Y, hY, hY0⟩ : ∃ Y : ℝ, Y ^ 2 = a ^ 2 * (1 - a ^ 2) ∧ 0 ≤ Y :=
      ⟨Real.sqrt _, Real.sq_sqrt hq, Real.sqrt_nonneg _⟩
    obtain ⟨hYa, hYd⟩ := bornes_hauteur a Y ha hY0 hY
    exact ⟨a, Y, hY, cas_verticale r a b Y hr1 ha hbig (by rw [hY]; exact hb) hY0 hYa hYd⟩
  · rcases le_or_gt (-31 / 200) a with ha3 | ha3
    · -- Cas 2 : près du croisement.
      exact ⟨0, 0, by norm_num, cas_origine r a b hr1 ha ha3 hb0 hsmall⟩
    · rcases le_or_gt (a + 1 - r) (-b) with hX | hX
      · -- Cas 3 : à gauche du point critique.
        exact ⟨-1, 0, by norm_num, cas_pointe r a b ha1 hb0 hX⟩
      · -- Cas 4 et 5 : à droite du point critique.
        refine ⟨-v, w, by rw [hw2]; ring, ?_⟩
        rw [hE]
        exact cas_contact r v w a b hr1 hr2 hv1 hv2 hw1 hb0 hsmall ha3 hX

/-- Couverture du lobe gauche pour tout `ρ ≥ r`. -/
theorem couverture_gauche (r v w ρ a b : ℝ) (hr1 : 519 / 1000 < r) (hr2 : r < 520 / 1000)
    (hv1 : 316 / 1000 < v) (hv2 : v < 3163 / 10000) (hw1 : 299 / 1000 < w)
    (hw2 : w ^ 2 = v ^ 2 * (1 - v ^ 2))
    (h20 : r ^ 2 + 12 * v ^ 2 + 8 * v - 4 = 0)
    (h21 : 3 * r ^ 2 - 8 * r + 4 - 4 * v ^ 2 * (1 + 2 * v) = 0)
    (hρ : r ≤ ρ) (ha : a ≤ 0) (hb : b ^ 2 ≤ a ^ 2 * (1 - a ^ 2)) :
    ∃ x y : ℝ, y ^ 2 = x ^ 2 * (1 - x ^ 2) ∧
      (x - a) ^ 2 + (y - b) ^ 2 ≤ (ρ * (1 - x) / 2) ^ 2 := by
  -- D'abord au seuil `ρ = r`, en se ramenant à `b ≥ 0` par symétrie.
  have hr : ∃ x y : ℝ, y ^ 2 = x ^ 2 * (1 - x ^ 2) ∧
      (x - a) ^ 2 + (y - b) ^ 2 ≤ (r * (1 - x) / 2) ^ 2 := by
    rcases le_total 0 b with hb0 | hb0
    · exact couverture_gauche_haut r v w a b hr1 hr2 hv1 hv2 hw1 hw2 h20 h21 ha hb0 hb
    · obtain ⟨x, y, hy, hd⟩ := couverture_gauche_haut r v w a (-b) hr1 hr2 hv1 hv2 hw1 hw2
        h20 h21 ha (by linarith) (by rw [neg_sq]; exact hb)
      exact ⟨x, -y, by rw [neg_sq]; exact hy, by linarith⟩
  -- Puis un rayon plus grand couvre davantage.
  obtain ⟨x, y, hy, hd⟩ := hr
  obtain ⟨-, -, hx1⟩ := lobe_borne x y hy.le
  have h1x : 0 ≤ 1 - x := by linarith
  have h0 : 0 ≤ r * (1 - x) / 2 := by
    have := mul_nonneg (show (0 : ℝ) ≤ r by linarith) h1x
    linarith
  have hm : r * (1 - x) / 2 ≤ ρ * (1 - x) / 2 := by
    have := mul_le_mul_of_nonneg_right hρ h1x
    linarith
  have := mul_self_le_mul_self h0 hm
  exact ⟨x, y, hy, by linarith⟩

/-- Encadrement de `w`, l'ordonnée du point de contact. -/
lemma bornes_w (v w : ℝ) (hv1 : 316 / 1000 < v) (hv2 : v < 3163 / 10000) (hw0 : 0 ≤ w)
    (hw2 : w ^ 2 = v ^ 2 * (1 - v ^ 2)) : 299 / 1000 < w := by
  have hva : 99856 / 1000000 < v ^ 2 := by nlinarith
  have hvb : v ^ 2 < 10004569 / 100000000 := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr hva) (sub_pos.mpr hvb)]

/-- `v² ≤ 1`, pour définir `w = v √(1 - v²)`. -/
lemma v_carre (v : ℝ) (hv1 : 316 / 1000 < v) (hv2 : v < 3163 / 10000) :
    0 ≤ v ^ 2 * (1 - v ^ 2) :=
  mul_nonneg (sq_nonneg v) (by nlinarith)

/-- Le point critique `(r - 1, 0)` est dans le lobe gauche. -/
lemma point_critique_lobe (r : ℝ) (hr1 : 519 / 1000 < r) (hr2 : r < 520 / 1000) :
    (0 : ℝ) ^ 2 ≤ (r - 1) ^ 2 * (1 - (r - 1) ^ 2) := by
  have hm : 0 ≤ 1 - (r - 1) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg (r - 1)) hm]

/-- **Seuil exact du lobe gauche à phase 90°.** Il existe une racine `r∗` de `P` dans
`(0,519 ; 0,520)` telle que, pour tout `ρ ≥ 0`, les disques recouvrent le lobe gauche
si et seulement si `ρ ≥ r∗`. -/
theorem seuil_lobe_gauche_complet : ∃ r : ℝ, P r = 0 ∧ 519 / 1000 < r ∧ r < 520 / 1000 ∧
    ∀ ρ : ℝ, 0 ≤ ρ →
      ((∀ a b : ℝ, a ≤ 0 → b ^ 2 ≤ a ^ 2 * (1 - a ^ 2) →
        ∃ x y : ℝ, y ^ 2 = x ^ 2 * (1 - x ^ 2) ∧
          (x - a) ^ 2 + (y - b) ^ 2 ≤ (ρ * (1 - x) / 2) ^ 2) ↔ r ≤ ρ) := by
  obtain ⟨r, v, hr1, hr2, hv, h20, h21⟩ := existe_contact
  obtain ⟨hv1, hv2⟩ := bornes_v r v hr1 hr2 hv h20
  -- Le point de contact `(-v, w)`, avec `w = v √(1 - v²)`.
  obtain ⟨w, hw2, hw0⟩ : ∃ w : ℝ, w ^ 2 = v ^ 2 * (1 - v ^ 2) ∧ 0 ≤ w :=
    ⟨Real.sqrt _, Real.sq_sqrt (v_carre v hv1 hv2), Real.sqrt_nonneg _⟩
  have hw1 : 299 / 1000 < w := bornes_w v w hv1 hv2 hw0 hw2
  refine ⟨r, contact_racine r v h20 h21 (by linarith), hr1, hr2, fun ρ hρ0 => ⟨?_, ?_⟩⟩
  · -- Nécessité : le point `(r - 1, 0)` reste libre si `ρ < r`.
    intro H
    by_contra hlt
    push_neg at hlt
    obtain ⟨x, y, hy, hd⟩ := H (r - 1) 0 (by linarith) (point_critique_lobe r hr1 hr2)
    have := point_libre_gauche ρ r v x y hρ0 hlt (by linarith) hv h20 h21 hy
    linarith
  · -- Suffisance.
    intro hρ a b ha hb
    exact couverture_gauche r v w ρ a b hr1 hr2 hv1 hv2 hw1 hw2 h20 h21 hρ ha hb

end ObreyLobeGauche
