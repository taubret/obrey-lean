/-
Copyright (c) 2026 Titouan Aubret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Titouan Aubret
-/
import Mathlib

/-!
# Boule pulsante à phase nulle : le seuil est entre 0,7576 et 0,7577

Dossier Obrey, note « Boule pulsante : seuils et démonstrations », section 6.
On prend `A = 1`. Le centre parcourt le huit `c(u) = (sin u, sin u cos u)` et, à phase
nulle, le rayon vaut `ρ (1 + cos u) / 2`. On écrit `s = sin u` et `c = cos u`, avec
`s² + c² = 1` : le centre est `(s, s c)` et le rayon `ρ (1 + c) / 2`.

La note estime numériquement le seuil de fermeture `ρ₀ ≃ 0,757666`, sans certifier que
c'est bien le seuil global. On démontre ici l'encadrement `0,7576 < ρ₀ ≤ 0,7577`.

## Résultats

* `Q_pos` : un polynôme de degré 8 est strictement positif sur ℝ. Le certificat est une
  somme de carrés à coefficients rationnels exacts.
* `point_libre` : pour `ρ ≤ 0,7576`, le point `(0,678875 ; -0,388749)` du lobe droit n'est
  dans aucun disque. C'est le point « dernier libre » de la note, arrondi.
* `couverture_droite` : pour `ρ = 0,7577`, tout point du rectangle `[0, 1] × [-1/2, 1/2]`
  est dans l'un des disques. La preuve découpe le rectangle en 302 cases ; chaque case
  tient dans un disque centré en un point rationnel du huit.
* `seuil_phase0` : **théorème principal**. Pour `ρ ≥ 0,7577`, les deux lobes sont
  comblés ; pour `ρ ≤ 0,7576`, ils ne le sont pas.

## Méthode

* Nécessité : avec `t = tan(u/2)`, la condition « le point est hors du disque » devient
  `Q(t) > 0` pour un polynôme `Q` de degré 8. On écrit `Q = A² + B² + R`, où `A` et `B`
  viennent d'une factorisation numérique arrondie, et `R` est positif terme à terme.
* Suffisance : les centres `(2t/(1+t²), 2t(1-t²)/(1+t²)²)` avec `t` rationnel sont des
  points rationnels du huit. Une case rectangulaire est dans un disque dès que ses quatre
  sommets y sont, puisqu'un disque est convexe.
-/

namespace ObreyPhase0

set_option maxHeartbeats 4000000 in
/-- Le certificat de positivité : somme de carrés plus un reste positif terme à terme. -/
theorem Q_pos (t : ℝ) :
    0 < (678875/1000000 * (1 + t ^ 2) - 2 * t) ^ 2 * (1 + t ^ 2) ^ 2 + (-388749/1000000 * (1 + t ^ 2) ^ 2 - 2 * t + 2 * t ^ 3) ^ 2 - (7576/10000) ^ 2 * (1 + t ^ 2) ^ 2 := by
  linarith [sq_nonneg ((-4830971323443/31250000000000) + (85729793297481/40000000000000)*t + (643872980531483/500000000000000)*t^2 + (-2729442904380087/1000000000000000)*t^3 + (782301764427257/1000000000000000)*t^4),
    sq_nonneg ((118911260542477/1000000000000000) + (-418674329876807/200000000000000)*t + (759509117156573/250000000000000)*t^2 + (-123952722797213/125000000000000)*t^3),
    sq_nonneg (1 + t), sq_nonneg (1 - t), sq_nonneg (t + t ^ 2), sq_nonneg (t - t ^ 2),
    sq_nonneg (t ^ 2 + t ^ 3), sq_nonneg (t ^ 2 - t ^ 3), sq_nonneg (t ^ 3 + t ^ 4),
    sq_nonneg (t ^ 3 - t ^ 4), sq_nonneg t, sq_nonneg (t ^ 2), sq_nonneg (t ^ 3),
    sq_nonneg (t ^ 4)]

set_option maxHeartbeats 4000000 in
/-- **Point libre.** Pour `0 ≤ ρ ≤ 0,7576`, le point `(0,678875 ; -0,388749)` est
strictement hors du disque centré en tout point `(s, s c)` du huit. -/
theorem point_libre (ρ s c : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 7576 / 10000)
    (hsc : s ^ 2 + c ^ 2 = 1) :
    (ρ * (1 + c) / 2) ^ 2 < (678875 / 1000000 - s) ^ 2 + (-388749 / 1000000 - s * c) ^ 2 := by
  have hc : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hmono : (ρ * (1 + c) / 2) ^ 2 ≤ (7576 / 10000 * (1 + c) / 2) ^ 2 := by
    have h0 : 0 ≤ ρ * (1 + c) / 2 := by
      have := mul_nonneg hρ0 (show (0 : ℝ) ≤ 1 + c by linarith)
      linarith
    have h1 : ρ * (1 + c) / 2 ≤ 7576 / 10000 * (1 + c) / 2 := by
      have := mul_le_mul_of_nonneg_right hρ (show (0 : ℝ) ≤ 1 + c by linarith)
      linarith
    have := mul_self_le_mul_self h0 h1
    linarith
  suffices h : (7576 / 10000 * (1 + c) / 2) ^ 2
      < (678875 / 1000000 - s) ^ 2 + (-388749 / 1000000 - s * c) ^ 2 by linarith
  rcases eq_or_lt_of_le hc with h | h
  · -- `c = -1` : le centre est l'origine et le rayon est nul.
    have hc' : c = -1 := h.symm
    have hs2 : s ^ 2 = 0 := by rw [hc'] at hsc; linarith
    have hs : s = 0 := (pow_eq_zero_iff two_ne_zero).mp hs2
    rw [hc', hs]
    norm_num
  · -- Sinon, on pose `t = s / (1 + c)`, c'est-à-dire `t = tan(u/2)`.
    have hk : 0 < 1 + c := by linarith
    obtain ⟨t, hst⟩ : ∃ t : ℝ, s = t * (1 + c) :=
      ⟨s / (1 + c), (div_mul_cancel₀ s hk.ne').symm⟩
    have h1 : (1 + c) * (t ^ 2 * (1 + c) + c - 1) = 0 := by
      linear_combination hsc - (s + t * (1 + c)) * hst
    have h2 : t ^ 2 * (1 + c) + c - 1 = 0 := (mul_eq_zero.mp h1).resolve_left hk.ne'
    have hkt : (1 + c) * (1 + t ^ 2) = 2 := by linear_combination h2
    have key : (1 + t ^ 2) ^ 4 * ((678875 / 1000000 - t * (1 + c)) ^ 2
        + (-388749 / 1000000 - t * (1 + c) * c) ^ 2 - (7576 / 10000 * (1 + c) / 2) ^ 2)
        = (678875/1000000 * (1 + t ^ 2) - 2 * t) ^ 2 * (1 + t ^ 2) ^ 2 + (-388749/1000000 * (1 + t ^ 2) ^ 2 - 2 * t + 2 * t ^ 3) ^ 2 - (7576/10000) ^ 2 * (1 + t ^ 2) ^ 2 := by
      linear_combination ((-2690427/6250000) + (-896809/6250000)*c + (98623/500000)*t + (388749/500000)*t*c + (37472337/6250000)*t^2 + (28559573/6250000)*t^2*c + (3)*t^2*c^2 + (1)*t^2*c^3 + (-481629/500000)*t^3 + (1166247/500000)*t^3*c + (2853191/1250000)*t^4 + (41059573/6250000)*t^4*c + (7)*t^4*c^2 + (3)*t^4*c^3 + (-1259127/500000)*t^5 + (1166247/500000)*t^5*c + (30353191/6250000)*t^6 + (17853191/6250000)*t^6*c + (5)*t^6*c^2 + (3)*t^6*c^3 + (-5431/4000)*t^7 + (388749/500000)*t^7*c + (1)*t^8 + (1)*t^8*c + (1)*t^8*c^2 + (1)*t^8*c^3) * hkt
    have hQ := Q_pos t
    have hT : 0 < (1 + t ^ 2) ^ 4 := by positivity
    rw [hst]
    by_contra hcon
    have hcon' := not_lt.mp hcon
    have := mul_nonpos_of_nonneg_of_nonpos hT.le
      (show (678875 / 1000000 - t * (1 + c)) ^ 2 + (-388749 / 1000000 - t * (1 + c) * c) ^ 2
        - (7576 / 10000 * (1 + c) / 2) ^ 2 ≤ 0 by linarith)
    linarith

set_option maxHeartbeats 0 in
/-- **Couverture à `ρ = 0,7577`.** Tout point du rectangle `[0, 1] × [-1/2, 1/2]`, qui
contient le lobe droit, est dans un disque centré en un point rationnel du huit. -/
theorem couverture_droite (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : -1 / 2 ≤ b)
    (hb1 : b ≤ 1 / 2) :
    ∃ s c : ℝ, s ^ 2 + c ^ 2 = 1 ∧ (a - s) ^ 2 + (b - s * c) ^ 2 ≤ (7577 / 10000 * (1 + c) / 2) ^ 2 := by
  rcases le_or_gt a (1/2:ℝ) with h1 | h1
  · exact ⟨(0:ℝ), (1:ℝ), by norm_num, by
      linarith [mul_nonneg (show (0:ℝ) ≤ a - (0:ℝ) by linarith) (show (0:ℝ) ≤ (1/2:ℝ) - a by linarith),
        mul_nonneg (show (0:ℝ) ≤ b - (-1/2:ℝ) by linarith) (show (0:ℝ) ≤ (1/2:ℝ) - b by linarith)]⟩
  · rcases le_or_gt b (0:ℝ) with h2 | h2
    · rcases le_or_gt a (3/4:ℝ) with h3 | h3
      · rcases le_or_gt b (-1/4:ℝ) with h4 | h4
        · rcases le_or_gt a (5/8:ℝ) with h5 | h5
          · rcases le_or_gt b (-3/8:ℝ) with h6 | h6
            · rcases le_or_gt a (9/16:ℝ) with h7 | h7
              · exact ⟨(1200/40009:ℝ), (39991/40009:ℝ), by norm_num, by
                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (1/2:ℝ) by linarith) (show (0:ℝ) ≤ (9/16:ℝ) - a by linarith),
                    mul_nonneg (show (0:ℝ) ≤ b - (-1/2:ℝ) by linarith) (show (0:ℝ) ≤ (-3/8:ℝ) - b by linarith)]⟩
              · rcases le_or_gt b (-7/16:ℝ) with h8 | h8
                · exact ⟨(9680/16241:ℝ), (-13041/16241:ℝ), by norm_num, by
                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (9/16:ℝ) by linarith) (show (0:ℝ) ≤ (5/8:ℝ) - a by linarith),
                      mul_nonneg (show (0:ℝ) ≤ b - (-1/2:ℝ) by linarith) (show (0:ℝ) ≤ (-7/16:ℝ) - b by linarith)]⟩
                · exact ⟨(13600/160289:ℝ), (159711/160289:ℝ), by norm_num, by
                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (9/16:ℝ) by linarith) (show (0:ℝ) ≤ (5/8:ℝ) - a by linarith),
                      mul_nonneg (show (0:ℝ) ≤ b - (-7/16:ℝ) by linarith) (show (0:ℝ) ≤ (-3/8:ℝ) - b by linarith)]⟩
            · exact ⟨(18400/160529:ℝ), (159471/160529:ℝ), by norm_num, by
                linarith [mul_nonneg (show (0:ℝ) ≤ a - (1/2:ℝ) by linarith) (show (0:ℝ) ≤ (5/8:ℝ) - a by linarith),
                  mul_nonneg (show (0:ℝ) ≤ b - (-3/8:ℝ) by linarith) (show (0:ℝ) ≤ (-1/4:ℝ) - b by linarith)]⟩
          · rcases le_or_gt b (-3/8:ℝ) with h9 | h9
            · rcases le_or_gt a (11/16:ℝ) with h10 | h10
              · rcases le_or_gt b (-7/16:ℝ) with h11 | h11
                · exact ⟨(855200/1302761:ℝ), (-982761/1302761:ℝ), by norm_num, by
                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (5/8:ℝ) by linarith) (show (0:ℝ) ≤ (11/16:ℝ) - a by linarith),
                      mul_nonneg (show (0:ℝ) ≤ b - (-1/2:ℝ) by linarith) (show (0:ℝ) ≤ (-7/16:ℝ) - b by linarith)]⟩
                · rcases le_or_gt a (21/32:ℝ) with h12 | h12
                  · rcases le_or_gt b (-13/32:ℝ) with h13 | h13
                    · exact ⟨(1725/2693:ℝ), (-2068/2693:ℝ), by norm_num, by
                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5/8:ℝ) by linarith) (show (0:ℝ) ≤ (21/32:ℝ) - a by linarith),
                          mul_nonneg (show (0:ℝ) ≤ b - (-7/16:ℝ) by linarith) (show (0:ℝ) ≤ (-13/32:ℝ) - b by linarith)]⟩
                    · exact ⟨(18400/160529:ℝ), (159471/160529:ℝ), by norm_num, by
                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5/8:ℝ) by linarith) (show (0:ℝ) ≤ (21/32:ℝ) - a by linarith),
                          mul_nonneg (show (0:ℝ) ≤ b - (-13/32:ℝ) by linarith) (show (0:ℝ) ≤ (-3/8:ℝ) - b by linarith)]⟩
                  · rcases le_or_gt b (-13/32:ℝ) with h14 | h14
                    · exact ⟨(807200/1178081:ℝ), (-858081/1178081:ℝ), by norm_num, by
                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (21/32:ℝ) by linarith) (show (0:ℝ) ≤ (11/16:ℝ) - a by linarith),
                          mul_nonneg (show (0:ℝ) ≤ b - (-7/16:ℝ) by linarith) (show (0:ℝ) ≤ (-13/32:ℝ) - b by linarith)]⟩
                    · rcases le_or_gt a (43/64:ℝ) with h15 | h15
                      · rcases le_or_gt b (-25/64:ℝ) with h16 | h16
                        · rcases le_or_gt a (85/128:ℝ) with h17 | h17
                          · rcases le_or_gt b (-51/128:ℝ) with h18 | h18
                            · rcases le_or_gt a (169/256:ℝ) with h19 | h19
                              · exact ⟨(18400/160529:ℝ), (159471/160529:ℝ), by norm_num, by
                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (21/32:ℝ) by linarith) (show (0:ℝ) ≤ (169/256:ℝ) - a by linarith),
                                    mul_nonneg (show (0:ℝ) ≤ b - (-13/32:ℝ) by linarith) (show (0:ℝ) ≤ (-51/128:ℝ) - b by linarith)]⟩
                              · rcases le_or_gt b (-103/256:ℝ) with h20 | h20
                                · exact ⟨(3100/4469:ℝ), (-3219/4469:ℝ), by norm_num, by
                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (169/256:ℝ) by linarith) (show (0:ℝ) ≤ (85/128:ℝ) - a by linarith),
                                      mul_nonneg (show (0:ℝ) ≤ b - (-13/32:ℝ) by linarith) (show (0:ℝ) ≤ (-103/256:ℝ) - b by linarith)]⟩
                                · exact ⟨(75050000/627253001:ℝ), (622746999/627253001:ℝ), by norm_num, by
                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (169/256:ℝ) by linarith) (show (0:ℝ) ≤ (85/128:ℝ) - a by linarith),
                                      mul_nonneg (show (0:ℝ) ≤ b - (-103/256:ℝ) by linarith) (show (0:ℝ) ≤ (-51/128:ℝ) - b by linarith)]⟩
                            · exact ⟨(122000/1003721:ℝ), (996279/1003721:ℝ), by norm_num, by
                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (21/32:ℝ) by linarith) (show (0:ℝ) ≤ (85/128:ℝ) - a by linarith),
                                  mul_nonneg (show (0:ℝ) ≤ b - (-51/128:ℝ) by linarith) (show (0:ℝ) ≤ (-25/64:ℝ) - b by linarith)]⟩
                          · rcases le_or_gt b (-51/128:ℝ) with h21 | h21
                            · exact ⟨(776800/1102841:ℝ), (-782841/1102841:ℝ), by norm_num, by
                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (85/128:ℝ) by linarith) (show (0:ℝ) ≤ (43/64:ℝ) - a by linarith),
                                  mul_nonneg (show (0:ℝ) ≤ b - (-13/32:ℝ) by linarith) (show (0:ℝ) ≤ (-51/128:ℝ) - b by linarith)]⟩
                            · rcases le_or_gt a (171/256:ℝ) with h22 | h22
                              · exact ⟨(77450000/627399401:ℝ), (622600599/627399401:ℝ), by norm_num, by
                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (85/128:ℝ) by linarith) (show (0:ℝ) ≤ (171/256:ℝ) - a by linarith),
                                    mul_nonneg (show (0:ℝ) ≤ b - (-51/128:ℝ) by linarith) (show (0:ℝ) ≤ (-25/64:ℝ) - b by linarith)]⟩
                              · rcases le_or_gt b (-101/256:ℝ) with h23 | h23
                                · rcases le_or_gt a (343/512:ℝ) with h24 | h24
                                  · rcases le_or_gt b (-203/512:ℝ) with h25 | h25
                                    · exact ⟨(47400/66169:ℝ), (-46169/66169:ℝ), by norm_num, by
                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (171/256:ℝ) by linarith) (show (0:ℝ) ≤ (343/512:ℝ) - a by linarith),
                                          mul_nonneg (show (0:ℝ) ≤ b - (-51/128:ℝ) by linarith) (show (0:ℝ) ≤ (-203/512:ℝ) - b by linarith)]⟩
                                    · exact ⟨(78650000/627474329:ℝ), (622525671/627474329:ℝ), by norm_num, by
                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (171/256:ℝ) by linarith) (show (0:ℝ) ≤ (343/512:ℝ) - a by linarith),
                                          mul_nonneg (show (0:ℝ) ≤ b - (-203/512:ℝ) by linarith) (show (0:ℝ) ≤ (-101/256:ℝ) - b by linarith)]⟩
                                  · rcases le_or_gt b (-203/512:ℝ) with h26 | h26
                                    · exact ⟨(29920/41369:ℝ), (-28569/41369:ℝ), by norm_num, by
                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (343/512:ℝ) by linarith) (show (0:ℝ) ≤ (43/64:ℝ) - a by linarith),
                                          mul_nonneg (show (0:ℝ) ≤ b - (-51/128:ℝ) by linarith) (show (0:ℝ) ≤ (-203/512:ℝ) - b by linarith)]⟩
                                    · rcases le_or_gt a (687/1024:ℝ) with h27 | h27
                                      · exact ⟨(78950000/627493241:ℝ), (622506759/627493241:ℝ), by norm_num, by
                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (343/512:ℝ) by linarith) (show (0:ℝ) ≤ (687/1024:ℝ) - a by linarith),
                                            mul_nonneg (show (0:ℝ) ≤ b - (-203/512:ℝ) by linarith) (show (0:ℝ) ≤ (-101/256:ℝ) - b by linarith)]⟩
                                      · rcases le_or_gt b (-405/1024:ℝ) with h28 | h28
                                        · exact ⟨(741600/1019329:ℝ), (-699329/1019329:ℝ), by norm_num, by
                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (687/1024:ℝ) by linarith) (show (0:ℝ) ≤ (43/64:ℝ) - a by linarith),
                                              mul_nonneg (show (0:ℝ) ≤ b - (-203/512:ℝ) by linarith) (show (0:ℝ) ≤ (-405/1024:ℝ) - b by linarith)]⟩
                                        · exact ⟨(79550000/627531281:ℝ), (622468719/627531281:ℝ), by norm_num, by
                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (687/1024:ℝ) by linarith) (show (0:ℝ) ≤ (43/64:ℝ) - a by linarith),
                                              mul_nonneg (show (0:ℝ) ≤ b - (-405/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-101/256:ℝ) - b by linarith)]⟩
                                · exact ⟨(79850000/627550409:ℝ), (622449591/627550409:ℝ), by norm_num, by
                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (171/256:ℝ) by linarith) (show (0:ℝ) ≤ (43/64:ℝ) - a by linarith),
                                      mul_nonneg (show (0:ℝ) ≤ b - (-101/256:ℝ) by linarith) (show (0:ℝ) ≤ (-25/64:ℝ) - b by linarith)]⟩
                        · exact ⟨(202500/1569061:ℝ), (1555939/1569061:ℝ), by norm_num, by
                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (21/32:ℝ) by linarith) (show (0:ℝ) ≤ (43/64:ℝ) - a by linarith),
                              mul_nonneg (show (0:ℝ) ≤ b - (-25/64:ℝ) by linarith) (show (0:ℝ) ≤ (-3/8:ℝ) - b by linarith)]⟩
                      · rcases le_or_gt b (-25/64:ℝ) with h29 | h29
                        · rcases le_or_gt a (87/128:ℝ) with h30 | h30
                          · rcases le_or_gt b (-51/128:ℝ) with h31 | h31
                            · exact ⟨(184400/252521:ℝ), (-172521/252521:ℝ), by norm_num, by
                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (43/64:ℝ) by linarith) (show (0:ℝ) ≤ (87/128:ℝ) - a by linarith),
                                  mul_nonneg (show (0:ℝ) ≤ b - (-13/32:ℝ) by linarith) (show (0:ℝ) ≤ (-51/128:ℝ) - b by linarith)]⟩
                            · rcases le_or_gt a (173/256:ℝ) with h32 | h32
                              · rcases le_or_gt b (-101/256:ℝ) with h33 | h33
                                · exact ⟨(735200/1004561:ℝ), (-684561/1004561:ℝ), by norm_num, by
                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (43/64:ℝ) by linarith) (show (0:ℝ) ≤ (173/256:ℝ) - a by linarith),
                                      mul_nonneg (show (0:ℝ) ≤ b - (-51/128:ℝ) by linarith) (show (0:ℝ) ≤ (-101/256:ℝ) - b by linarith)]⟩
                                · rcases le_or_gt a (345/512:ℝ) with h34 | h34
                                  · rcases le_or_gt b (-201/512:ℝ) with h35 | h35
                                    · rcases le_or_gt a (689/1024:ℝ) with h36 | h36
                                      · exact ⟨(80150000/627569609:ℝ), (622430391/627569609:ℝ), by norm_num, by
                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (43/64:ℝ) by linarith) (show (0:ℝ) ≤ (689/1024:ℝ) - a by linarith),
                                            mul_nonneg (show (0:ℝ) ≤ b - (-101/256:ℝ) by linarith) (show (0:ℝ) ≤ (-201/512:ℝ) - b by linarith)]⟩
                                      · rcases le_or_gt b (-403/1024:ℝ) with h37 | h37
                                        · exact ⟨(7280/9881:ℝ), (-6681/9881:ℝ), by norm_num, by
                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (689/1024:ℝ) by linarith) (show (0:ℝ) ≤ (345/512:ℝ) - a by linarith),
                                              mul_nonneg (show (0:ℝ) ≤ b - (-101/256:ℝ) by linarith) (show (0:ℝ) ≤ (-403/1024:ℝ) - b by linarith)]⟩
                                        · exact ⟨(3230000/25104329:ℝ), (24895671/25104329:ℝ), by norm_num, by
                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (689/1024:ℝ) by linarith) (show (0:ℝ) ≤ (345/512:ℝ) - a by linarith),
                                              mul_nonneg (show (0:ℝ) ≤ b - (-403/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-201/512:ℝ) - b by linarith)]⟩
                                    · exact ⟨(81050000/627627641:ℝ), (622372359/627627641:ℝ), by norm_num, by
                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (43/64:ℝ) by linarith) (show (0:ℝ) ≤ (345/512:ℝ) - a by linarith),
                                          mul_nonneg (show (0:ℝ) ≤ b - (-201/512:ℝ) by linarith) (show (0:ℝ) ≤ (-25/64:ℝ) - b by linarith)]⟩
                                  · rcases le_or_gt b (-201/512:ℝ) with h38 | h38
                                    · rcases le_or_gt a (691/1024:ℝ) with h39 | h39
                                      · rcases le_or_gt b (-403/1024:ℝ) with h40 | h40
                                        · exact ⟨(180400/243401:ℝ), (-163401/243401:ℝ), by norm_num, by
                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (345/512:ℝ) by linarith) (show (0:ℝ) ≤ (691/1024:ℝ) - a by linarith),
                                              mul_nonneg (show (0:ℝ) ≤ b - (-101/256:ℝ) by linarith) (show (0:ℝ) ≤ (-403/1024:ℝ) - b by linarith)]⟩
                                        · rcases le_or_gt a (1381/2048:ℝ) with h41 | h41
                                          · exact ⟨(20225000/156904481:ℝ), (155595519/156904481:ℝ), by norm_num, by
                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (345/512:ℝ) by linarith) (show (0:ℝ) ≤ (1381/2048:ℝ) - a by linarith),
                                                mul_nonneg (show (0:ℝ) ≤ b - (-403/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-201/512:ℝ) - b by linarith)]⟩
                                          · exact ⟨(2800/3761:ℝ), (-2511/3761:ℝ), by norm_num, by
                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (1381/2048:ℝ) by linarith) (show (0:ℝ) ≤ (691/1024:ℝ) - a by linarith),
                                                mul_nonneg (show (0:ℝ) ≤ b - (-403/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-201/512:ℝ) - b by linarith)]⟩
                                      · exact ⟨(712800/953881:ℝ), (-633881/953881:ℝ), by norm_num, by
                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (691/1024:ℝ) by linarith) (show (0:ℝ) ≤ (173/256:ℝ) - a by linarith),
                                            mul_nonneg (show (0:ℝ) ≤ b - (-101/256:ℝ) by linarith) (show (0:ℝ) ≤ (-201/512:ℝ) - b by linarith)]⟩
                                    · rcases le_or_gt a (691/1024:ℝ) with h42 | h42
                                      · exact ⟨(81350000/627647129:ℝ), (622352871/627647129:ℝ), by norm_num, by
                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (345/512:ℝ) by linarith) (show (0:ℝ) ≤ (691/1024:ℝ) - a by linarith),
                                            mul_nonneg (show (0:ℝ) ≤ b - (-201/512:ℝ) by linarith) (show (0:ℝ) ≤ (-25/64:ℝ) - b by linarith)]⟩
                                      · rcases le_or_gt b (-401/1024:ℝ) with h43 | h43
                                        · rcases le_or_gt a (1383/2048:ℝ) with h44 | h44
                                          · rcases le_or_gt b (-803/2048:ℝ) with h45 | h45
                                            · rcases le_or_gt a (2765/4096:ℝ) with h46 | h46
                                              · exact ⟨(5087500/39228149:ℝ), (38896851/39228149:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (691/1024:ℝ) by linarith) (show (0:ℝ) ≤ (2765/4096:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-201/512:ℝ) by linarith) (show (0:ℝ) ≤ (-803/2048:ℝ) - b by linarith)]⟩
                                              · exact ⟨(11100/14821:ℝ), (-9821/14821:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (2765/4096:ℝ) by linarith) (show (0:ℝ) ≤ (1383/2048:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-201/512:ℝ) by linarith) (show (0:ℝ) ≤ (-803/2048:ℝ) - b by linarith)]⟩
                                            · exact ⟨(81650000/627666689:ℝ), (622333311/627666689:ℝ), by norm_num, by
                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (691/1024:ℝ) by linarith) (show (0:ℝ) ≤ (1383/2048:ℝ) - a by linarith),
                                                  mul_nonneg (show (0:ℝ) ≤ b - (-803/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-401/1024:ℝ) - b by linarith)]⟩
                                          · rcases le_or_gt b (-803/2048:ℝ) with h47 | h47
                                            · exact ⟨(177200/236249:ℝ), (-156249/236249:ℝ), by norm_num, by
                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (1383/2048:ℝ) by linarith) (show (0:ℝ) ≤ (173/256:ℝ) - a by linarith),
                                                  mul_nonneg (show (0:ℝ) ≤ b - (-201/512:ℝ) by linarith) (show (0:ℝ) ≤ (-803/2048:ℝ) - b by linarith)]⟩
                                            · rcases le_or_gt a (2767/4096:ℝ) with h48 | h48
                                              · exact ⟨(20425000/156917489:ℝ), (155582511/156917489:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (1383/2048:ℝ) by linarith) (show (0:ℝ) ≤ (2767/4096:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-803/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-401/1024:ℝ) - b by linarith)]⟩
                                              · rcases le_or_gt b (-1605/4096:ℝ) with h49 | h49
                                                · exact ⟨(706400/939689:ℝ), (-619689/939689:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (2767/4096:ℝ) by linarith) (show (0:ℝ) ≤ (173/256:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-803/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-1605/4096:ℝ) - b by linarith)]⟩
                                                · exact ⟨(81850000/627679769:ℝ), (622320231/627679769:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (2767/4096:ℝ) by linarith) (show (0:ℝ) ≤ (173/256:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-1605/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-401/1024:ℝ) - b by linarith)]⟩
                                        · exact ⟨(81950000/627686321:ℝ), (622313679/627686321:ℝ), by norm_num, by
                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (691/1024:ℝ) by linarith) (show (0:ℝ) ≤ (173/256:ℝ) - a by linarith),
                                              mul_nonneg (show (0:ℝ) ≤ b - (-401/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-25/64:ℝ) - b by linarith)]⟩
                              · rcases le_or_gt b (-101/256:ℝ) with h50 | h50
                                · exact ⟨(28320/37729:ℝ), (-24929/37729:ℝ), by norm_num, by
                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (173/256:ℝ) by linarith) (show (0:ℝ) ≤ (87/128:ℝ) - a by linarith),
                                      mul_nonneg (show (0:ℝ) ≤ b - (-51/128:ℝ) by linarith) (show (0:ℝ) ≤ (-101/256:ℝ) - b by linarith)]⟩
                                · rcases le_or_gt a (347/512:ℝ) with h51 | h51
                                  · rcases le_or_gt b (-201/512:ℝ) with h52 | h52
                                    · exact ⟨(176400/234481:ℝ), (-154481/234481:ℝ), by norm_num, by
                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (173/256:ℝ) by linarith) (show (0:ℝ) ≤ (347/512:ℝ) - a by linarith),
                                          mul_nonneg (show (0:ℝ) ≤ b - (-101/256:ℝ) by linarith) (show (0:ℝ) ≤ (-201/512:ℝ) - b by linarith)]⟩
                                    · rcases le_or_gt a (693/1024:ℝ) with h53 | h53
                                      · rcases le_or_gt b (-401/1024:ℝ) with h54 | h54
                                        · exact ⟨(55/73:ℝ), (-48/73:ℝ), by norm_num, by
                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (173/256:ℝ) by linarith) (show (0:ℝ) ≤ (693/1024:ℝ) - a by linarith),
                                              mul_nonneg (show (0:ℝ) ≤ b - (-201/512:ℝ) by linarith) (show (0:ℝ) ≤ (-401/1024:ℝ) - b by linarith)]⟩
                                        · rcases le_or_gt a (1385/2048:ℝ) with h55 | h55
                                          · rcases le_or_gt b (-801/2048:ℝ) with h56 | h56
                                            · rcases le_or_gt a (2769/4096:ℝ) with h57 | h57
                                              · exact ⟨(25625/196153:ℝ), (194472/196153:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (173/256:ℝ) by linarith) (show (0:ℝ) ≤ (2769/4096:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-401/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-801/2048:ℝ) - b by linarith)]⟩
                                              · rcases le_or_gt b (-1603/4096:ℝ) with h58 | h58
                                                · exact ⟨(43800/57961:ℝ), (-37961/57961:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (2769/4096:ℝ) by linarith) (show (0:ℝ) ≤ (1385/2048:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-401/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-1603/4096:ℝ) - b by linarith)]⟩
                                                · exact ⟨(82150000/627699449:ℝ), (622300551/627699449:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (2769/4096:ℝ) by linarith) (show (0:ℝ) ≤ (1385/2048:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-1603/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-801/2048:ℝ) - b by linarith)]⟩
                                            · exact ⟨(3290000/25108241:ℝ), (24891759/25108241:ℝ), by norm_num, by
                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (173/256:ℝ) by linarith) (show (0:ℝ) ≤ (1385/2048:ℝ) - a by linarith),
                                                  mul_nonneg (show (0:ℝ) ≤ b - (-801/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-25/64:ℝ) - b by linarith)]⟩
                                          · rcases le_or_gt b (-801/2048:ℝ) with h59 | h59
                                            · exact ⟨(698400/922129:ℝ), (-602129/922129:ℝ), by norm_num, by
                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (1385/2048:ℝ) by linarith) (show (0:ℝ) ≤ (693/1024:ℝ) - a by linarith),
                                                  mul_nonneg (show (0:ℝ) ≤ b - (-401/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-801/2048:ℝ) - b by linarith)]⟩
                                            · rcases le_or_gt a (2771/4096:ℝ) with h60 | h60
                                              · exact ⟨(20575000/156927329:ℝ), (155572671/156927329:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (1385/2048:ℝ) by linarith) (show (0:ℝ) ≤ (2771/4096:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-801/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-25/64:ℝ) - b by linarith)]⟩
                                              · rcases le_or_gt b (-1601/4096:ℝ) with h61 | h61
                                                · rcases le_or_gt a (5543/8192:ℝ) with h62 | h62
                                                  · exact ⟨(82350000/627712609:ℝ), (622287391/627712609:ℝ), by norm_num, by
                                                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (2771/4096:ℝ) by linarith) (show (0:ℝ) ≤ (5543/8192:ℝ) - a by linarith),
                                                        mul_nonneg (show (0:ℝ) ≤ b - (-801/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-1601/4096:ℝ) - b by linarith)]⟩
                                                  · exact ⟨(43400/57089:ℝ), (-37089/57089:ℝ), by norm_num, by
                                                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (5543/8192:ℝ) by linarith) (show (0:ℝ) ≤ (693/1024:ℝ) - a by linarith),
                                                        mul_nonneg (show (0:ℝ) ≤ b - (-801/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-1601/4096:ℝ) - b by linarith)]⟩
                                                · exact ⟨(82450000/627719201:ℝ), (622280799/627719201:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (2771/4096:ℝ) by linarith) (show (0:ℝ) ≤ (693/1024:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-1601/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-25/64:ℝ) - b by linarith)]⟩
                                      · rcases le_or_gt b (-401/1024:ℝ) with h63 | h63
                                        · exact ⟨(695200/915161:ℝ), (-595161/915161:ℝ), by norm_num, by
                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (693/1024:ℝ) by linarith) (show (0:ℝ) ≤ (347/512:ℝ) - a by linarith),
                                              mul_nonneg (show (0:ℝ) ≤ b - (-201/512:ℝ) by linarith) (show (0:ℝ) ≤ (-401/1024:ℝ) - b by linarith)]⟩
                                        · rcases le_or_gt a (1387/2048:ℝ) with h64 | h64
                                          · rcases le_or_gt b (-801/2048:ℝ) with h65 | h65
                                            · exact ⟨(43400/57089:ℝ), (-37089/57089:ℝ), by norm_num, by
                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (693/1024:ℝ) by linarith) (show (0:ℝ) ≤ (1387/2048:ℝ) - a by linarith),
                                                  mul_nonneg (show (0:ℝ) ≤ b - (-401/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-801/2048:ℝ) - b by linarith)]⟩
                                            · rcases le_or_gt a (2773/4096:ℝ) with h66 | h66
                                              · rcases le_or_gt b (-1601/4096:ℝ) with h67 | h67
                                                · exact ⟨(693600/911689:ℝ), (-591689/911689:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (693/1024:ℝ) by linarith) (show (0:ℝ) ≤ (2773/4096:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-801/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-1601/4096:ℝ) - b by linarith)]⟩
                                                · rcases le_or_gt a (5545/8192:ℝ) with h68 | h68
                                                  · exact ⟨(33000/251089:ℝ), (248911/251089:ℝ), by norm_num, by
                                                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (693/1024:ℝ) by linarith) (show (0:ℝ) ≤ (5545/8192:ℝ) - a by linarith),
                                                        mul_nonneg (show (0:ℝ) ≤ b - (-1601/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-25/64:ℝ) - b by linarith)]⟩
                                                  · exact ⟨(27680/36329:ℝ), (-23529/36329:ℝ), by norm_num, by
                                                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (5545/8192:ℝ) by linarith) (show (0:ℝ) ≤ (2773/4096:ℝ) - a by linarith),
                                                        mul_nonneg (show (0:ℝ) ≤ b - (-1601/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-25/64:ℝ) - b by linarith)]⟩
                                              · exact ⟨(690400/904769:ℝ), (-584769/904769:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (2773/4096:ℝ) by linarith) (show (0:ℝ) ≤ (1387/2048:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-801/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-25/64:ℝ) - b by linarith)]⟩
                                          · exact ⟨(1720/2249:ℝ), (-1449/2249:ℝ), by norm_num, by
                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (1387/2048:ℝ) by linarith) (show (0:ℝ) ≤ (347/512:ℝ) - a by linarith),
                                                mul_nonneg (show (0:ℝ) ≤ b - (-401/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-25/64:ℝ) - b by linarith)]⟩
                                  · exact ⟨(170800/222329:ℝ), (-142329/222329:ℝ), by norm_num, by
                                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (347/512:ℝ) by linarith) (show (0:ℝ) ≤ (87/128:ℝ) - a by linarith),
                                        mul_nonneg (show (0:ℝ) ≤ b - (-101/256:ℝ) by linarith) (show (0:ℝ) ≤ (-25/64:ℝ) - b by linarith)]⟩
                          · exact ⟨(414060000/528614209:ℝ), (-328614209/528614209:ℝ), by norm_num, by
                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (87/128:ℝ) by linarith) (show (0:ℝ) ≤ (11/16:ℝ) - a by linarith),
                                mul_nonneg (show (0:ℝ) ≤ b - (-13/32:ℝ) by linarith) (show (0:ℝ) ≤ (-25/64:ℝ) - b by linarith)]⟩
                        · rcases le_or_gt a (87/128:ℝ) with h69 | h69
                          · rcases le_or_gt b (-49/128:ℝ) with h70 | h70
                            · rcases le_or_gt a (173/256:ℝ) with h71 | h71
                              · exact ⟨(3290000/25108241:ℝ), (24891759/25108241:ℝ), by norm_num, by
                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (43/64:ℝ) by linarith) (show (0:ℝ) ≤ (173/256:ℝ) - a by linarith),
                                    mul_nonneg (show (0:ℝ) ≤ b - (-25/64:ℝ) by linarith) (show (0:ℝ) ≤ (-49/128:ℝ) - b by linarith)]⟩
                              · rcases le_or_gt b (-99/256:ℝ) with h72 | h72
                                · rcases le_or_gt a (347/512:ℝ) with h73 | h73
                                  · rcases le_or_gt b (-199/512:ℝ) with h74 | h74
                                    · rcases le_or_gt a (693/1024:ℝ) with h75 | h75
                                      · exact ⟨(82550000/627725801:ℝ), (622274199/627725801:ℝ), by norm_num, by
                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (173/256:ℝ) by linarith) (show (0:ℝ) ≤ (693/1024:ℝ) - a by linarith),
                                            mul_nonneg (show (0:ℝ) ≤ b - (-25/64:ℝ) by linarith) (show (0:ℝ) ≤ (-199/512:ℝ) - b by linarith)]⟩
                                      · rcases le_or_gt b (-399/1024:ℝ) with h76 | h76
                                        · rcases le_or_gt a (1387/2048:ℝ) with h77 | h77
                                          · rcases le_or_gt b (-799/2048:ℝ) with h78 | h78
                                            · rcases le_or_gt a (2773/4096:ℝ) with h79 | h79
                                              · exact ⟨(5162500/39233069:ℝ), (38891931/39233069:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (693/1024:ℝ) by linarith) (show (0:ℝ) ≤ (2773/4096:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-25/64:ℝ) by linarith) (show (0:ℝ) ≤ (-799/2048:ℝ) - b by linarith)]⟩
                                              · rcases le_or_gt b (-1599/4096:ℝ) with h80 | h80
                                                · rcases le_or_gt a (5547/8192:ℝ) with h81 | h81
                                                  · exact ⟨(82650000/627732409:ℝ), (622267591/627732409:ℝ), by norm_num, by
                                                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (2773/4096:ℝ) by linarith) (show (0:ℝ) ≤ (5547/8192:ℝ) - a by linarith),
                                                        mul_nonneg (show (0:ℝ) ≤ b - (-25/64:ℝ) by linarith) (show (0:ℝ) ≤ (-1599/4096:ℝ) - b by linarith)]⟩
                                                  · rcases le_or_gt b (-3199/8192:ℝ) with h82 | h82
                                                    · exact ⟨(688800/901321:ℝ), (-581321/901321:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5547/8192:ℝ) by linarith) (show (0:ℝ) ≤ (1387/2048:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-25/64:ℝ) by linarith) (show (0:ℝ) ≤ (-3199/8192:ℝ) - b by linarith)]⟩
                                                    · rcases le_or_gt a (11095/16384:ℝ) with h83 | h83
                                                      · exact ⟨(20675000/156933929:ℝ), (155566071/156933929:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (5547/8192:ℝ) by linarith) (show (0:ℝ) ≤ (11095/16384:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-3199/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-1599/4096:ℝ) - b by linarith)]⟩
                                                      · exact ⟨(1720/2249:ℝ), (-1449/2249:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (11095/16384:ℝ) by linarith) (show (0:ℝ) ≤ (1387/2048:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-3199/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-1599/4096:ℝ) - b by linarith)]⟩
                                                · exact ⟨(3310000/25109561:ℝ), (24890439/25109561:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (2773/4096:ℝ) by linarith) (show (0:ℝ) ≤ (1387/2048:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-1599/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-799/2048:ℝ) - b by linarith)]⟩
                                            · exact ⟨(82850000/627745649:ℝ), (622254351/627745649:ℝ), by norm_num, by
                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (693/1024:ℝ) by linarith) (show (0:ℝ) ≤ (1387/2048:ℝ) - a by linarith),
                                                  mul_nonneg (show (0:ℝ) ≤ b - (-799/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-399/1024:ℝ) - b by linarith)]⟩
                                          · rcases le_or_gt b (-799/2048:ℝ) with h84 | h84
                                            · rcases le_or_gt a (2775/4096:ℝ) with h85 | h85
                                              · rcases le_or_gt b (-1599/4096:ℝ) with h86 | h86
                                                · exact ⟨(1720/2249:ℝ), (-1449/2249:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (1387/2048:ℝ) by linarith) (show (0:ℝ) ≤ (2775/4096:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-25/64:ℝ) by linarith) (show (0:ℝ) ≤ (-1599/4096:ℝ) - b by linarith)]⟩
                                                · rcases le_or_gt a (5549/8192:ℝ) with h87 | h87
                                                  · rcases le_or_gt b (-3197/8192:ℝ) with h88 | h88
                                                    · rcases le_or_gt a (11097/16384:ℝ) with h89 | h89
                                                      · exact ⟨(646875/4904237:ℝ), (4861388/4904237:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (1387/2048:ℝ) by linarith) (show (0:ℝ) ≤ (11097/16384:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-1599/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-3197/8192:ℝ) - b by linarith)]⟩
                                                      · exact ⟨(171600/224041:ℝ), (-144041/224041:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (11097/16384:ℝ) by linarith) (show (0:ℝ) ≤ (5549/8192:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-1599/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-3197/8192:ℝ) - b by linarith)]⟩
                                                    · exact ⟨(82850000/627745649:ℝ), (622254351/627745649:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (1387/2048:ℝ) by linarith) (show (0:ℝ) ≤ (5549/8192:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-3197/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-799/2048:ℝ) - b by linarith)]⟩
                                                  · rcases le_or_gt b (-3197/8192:ℝ) with h90 | h90
                                                    · exact ⟨(171600/224041:ℝ), (-144041/224041:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5549/8192:ℝ) by linarith) (show (0:ℝ) ≤ (2775/4096:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-1599/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-3197/8192:ℝ) - b by linarith)]⟩
                                                    · rcases le_or_gt a (11099/16384:ℝ) with h91 | h91
                                                      · exact ⟨(82850000/627745649:ℝ), (622254351/627745649:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (5549/8192:ℝ) by linarith) (show (0:ℝ) ≤ (11099/16384:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-3197/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-799/2048:ℝ) - b by linarith)]⟩
                                                      · exact ⟨(10700/13949:ℝ), (-8949/13949:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (11099/16384:ℝ) by linarith) (show (0:ℝ) ≤ (2775/4096:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-3197/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-799/2048:ℝ) - b by linarith)]⟩
                                              · exact ⟨(10700/13949:ℝ), (-8949/13949:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (2775/4096:ℝ) by linarith) (show (0:ℝ) ≤ (347/512:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-25/64:ℝ) by linarith) (show (0:ℝ) ≤ (-799/2048:ℝ) - b by linarith)]⟩
                                            · rcases le_or_gt a (2775/4096:ℝ) with h92 | h92
                                              · exact ⟨(20725000/156937241:ℝ), (155562759/156937241:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (1387/2048:ℝ) by linarith) (show (0:ℝ) ≤ (2775/4096:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-799/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-399/1024:ℝ) - b by linarith)]⟩
                                              · rcases le_or_gt b (-1597/4096:ℝ) with h93 | h93
                                                · rcases le_or_gt a (5551/8192:ℝ) with h94 | h94
                                                  · rcases le_or_gt b (-3195/8192:ℝ) with h95 | h95
                                                    · rcases le_or_gt a (11101/16384:ℝ) with h96 | h96
                                                      · exact ⟨(82950000/627752281:ℝ), (622247719/627752281:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (2775/4096:ℝ) by linarith) (show (0:ℝ) ≤ (11101/16384:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-799/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-3195/8192:ℝ) - b by linarith)]⟩
                                                      · exact ⟨(170800/222329:ℝ), (-142329/222329:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (11101/16384:ℝ) by linarith) (show (0:ℝ) ≤ (5551/8192:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-799/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-3195/8192:ℝ) - b by linarith)]⟩
                                                    · exact ⟨(207500/1569389:ℝ), (1555611/1569389:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (2775/4096:ℝ) by linarith) (show (0:ℝ) ≤ (5551/8192:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-3195/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-1597/4096:ℝ) - b by linarith)]⟩
                                                  · rcases le_or_gt b (-3195/8192:ℝ) with h97 | h97
                                                    · exact ⟨(170800/222329:ℝ), (-142329/222329:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5551/8192:ℝ) by linarith) (show (0:ℝ) ≤ (347/512:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-799/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-3195/8192:ℝ) - b by linarith)]⟩
                                                    · rcases le_or_gt a (11103/16384:ℝ) with h98 | h98
                                                      · exact ⟨(207500/1569389:ℝ), (1555611/1569389:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (5551/8192:ℝ) by linarith) (show (0:ℝ) ≤ (11103/16384:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-3195/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-1597/4096:ℝ) - b by linarith)]⟩
                                                      · rcases le_or_gt b (-6389/16384:ℝ) with h99 | h99
                                                        · exact ⟨(682400/887609:ℝ), (-567609/887609:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11103/16384:ℝ) by linarith) (show (0:ℝ) ≤ (347/512:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-3195/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-6389/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(83050000/627758921:ℝ), (622241079/627758921:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11103/16384:ℝ) by linarith) (show (0:ℝ) ≤ (347/512:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6389/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-1597/4096:ℝ) - b by linarith)]⟩
                                                · exact ⟨(83050000/627758921:ℝ), (622241079/627758921:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (2775/4096:ℝ) by linarith) (show (0:ℝ) ≤ (347/512:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-1597/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-399/1024:ℝ) - b by linarith)]⟩
                                        · exact ⟨(83150000/627765569:ℝ), (622234431/627765569:ℝ), by norm_num, by
                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (693/1024:ℝ) by linarith) (show (0:ℝ) ≤ (347/512:ℝ) - a by linarith),
                                              mul_nonneg (show (0:ℝ) ≤ b - (-399/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-199/512:ℝ) - b by linarith)]⟩
                                    · exact ⟨(83450000/627785561:ℝ), (622214439/627785561:ℝ), by norm_num, by
                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (173/256:ℝ) by linarith) (show (0:ℝ) ≤ (347/512:ℝ) - a by linarith),
                                          mul_nonneg (show (0:ℝ) ≤ b - (-199/512:ℝ) by linarith) (show (0:ℝ) ≤ (-99/256:ℝ) - b by linarith)]⟩
                                  · rcases le_or_gt b (-199/512:ℝ) with h100 | h100
                                    · rcases le_or_gt a (695/1024:ℝ) with h101 | h101
                                      · rcases le_or_gt b (-399/1024:ℝ) with h102 | h102
                                        · rcases le_or_gt a (1389/2048:ℝ) with h103 | h103
                                          · rcases le_or_gt b (-799/2048:ℝ) with h104 | h104
                                            · exact ⟨(42600/55369:ℝ), (-35369/55369:ℝ), by norm_num, by
                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (347/512:ℝ) by linarith) (show (0:ℝ) ≤ (1389/2048:ℝ) - a by linarith),
                                                  mul_nonneg (show (0:ℝ) ≤ b - (-25/64:ℝ) by linarith) (show (0:ℝ) ≤ (-799/2048:ℝ) - b by linarith)]⟩
                                            · rcases le_or_gt a (2777/4096:ℝ) with h105 | h105
                                              · rcases le_or_gt b (-1597/4096:ℝ) with h106 | h106
                                                · exact ⟨(680800/884201:ℝ), (-564201/884201:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (347/512:ℝ) by linarith) (show (0:ℝ) ≤ (2777/4096:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-799/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-1597/4096:ℝ) - b by linarith)]⟩
                                                · rcases le_or_gt a (5553/8192:ℝ) with h107 | h107
                                                  · rcases le_or_gt b (-3193/8192:ℝ) with h108 | h108
                                                    · rcases le_or_gt a (11105/16384:ℝ) with h109 | h109
                                                      · exact ⟨(20775000/156940561:ℝ), (155559439/156940561:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (347/512:ℝ) by linarith) (show (0:ℝ) ≤ (11105/16384:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-1597/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-3193/8192:ℝ) - b by linarith)]⟩
                                                      · rcases le_or_gt b (-6387/16384:ℝ) with h110 | h110
                                                        · exact ⟨(272/353:ℝ), (-225/353:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11105/16384:ℝ) by linarith) (show (0:ℝ) ≤ (5553/8192:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-1597/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-6387/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(20775000/156940561:ℝ), (155559439/156940561:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11105/16384:ℝ) by linarith) (show (0:ℝ) ≤ (5553/8192:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6387/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-3193/8192:ℝ) - b by linarith)]⟩
                                                    · exact ⟨(83150000/627765569:ℝ), (622234431/627765569:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (347/512:ℝ) by linarith) (show (0:ℝ) ≤ (5553/8192:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-3193/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-399/1024:ℝ) - b by linarith)]⟩
                                                  · rcases le_or_gt b (-3193/8192:ℝ) with h111 | h111
                                                    · exact ⟨(679200/880801:ℝ), (-560801/880801:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5553/8192:ℝ) by linarith) (show (0:ℝ) ≤ (2777/4096:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-1597/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-3193/8192:ℝ) - b by linarith)]⟩
                                                    · rcases le_or_gt a (11107/16384:ℝ) with h112 | h112
                                                      · exact ⟨(83150000/627765569:ℝ), (622234431/627765569:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (5553/8192:ℝ) by linarith) (show (0:ℝ) ≤ (11107/16384:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-3193/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-399/1024:ℝ) - b by linarith)]⟩
                                                      · rcases le_or_gt b (-6385/16384:ℝ) with h113 | h113
                                                        · exact ⟨(1325/1717:ℝ), (-1092/1717:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11107/16384:ℝ) by linarith) (show (0:ℝ) ≤ (2777/4096:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-3193/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-6385/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(1300000/9808889:ℝ), (9722361/9808889:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11107/16384:ℝ) by linarith) (show (0:ℝ) ≤ (2777/4096:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6385/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-399/1024:ℝ) - b by linarith)]⟩
                                              · exact ⟨(677600/877409:ℝ), (-557409/877409:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (2777/4096:ℝ) by linarith) (show (0:ℝ) ≤ (1389/2048:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-799/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-399/1024:ℝ) - b by linarith)]⟩
                                          · exact ⟨(421940000/545083409:ℝ), (-345083409/545083409:ℝ), by norm_num, by
                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (1389/2048:ℝ) by linarith) (show (0:ℝ) ≤ (695/1024:ℝ) - a by linarith),
                                                mul_nonneg (show (0:ℝ) ≤ b - (-25/64:ℝ) by linarith) (show (0:ℝ) ≤ (-399/1024:ℝ) - b by linarith)]⟩
                                        · rcases le_or_gt a (1389/2048:ℝ) with h114 | h114
                                          · rcases le_or_gt b (-797/2048:ℝ) with h115 | h115
                                            · rcases le_or_gt a (2777/4096:ℝ) with h116 | h116
                                              · exact ⟨(1300000/9808889:ℝ), (9722361/9808889:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (347/512:ℝ) by linarith) (show (0:ℝ) ≤ (2777/4096:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-399/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-797/2048:ℝ) - b by linarith)]⟩
                                              · rcases le_or_gt b (-1595/4096:ℝ) with h117 | h117
                                                · rcases le_or_gt a (5555/8192:ℝ) with h118 | h118
                                                  · rcases le_or_gt b (-3191/8192:ℝ) with h119 | h119
                                                    · rcases le_or_gt a (11109/16384:ℝ) with h120 | h120
                                                      · exact ⟨(3330000/25110889:ℝ), (24889111/25110889:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (2777/4096:ℝ) by linarith) (show (0:ℝ) ≤ (11109/16384:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-399/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-3191/8192:ℝ) - b by linarith)]⟩
                                                      · rcases le_or_gt b (-6383/16384:ℝ) with h121 | h121
                                                        · exact ⟨(169200/218929:ℝ), (-138929/218929:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11109/16384:ℝ) by linarith) (show (0:ℝ) ≤ (5555/8192:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-399/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-6383/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(3330000/25110889:ℝ), (24889111/25110889:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11109/16384:ℝ) by linarith) (show (0:ℝ) ≤ (5555/8192:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6383/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-3191/8192:ℝ) - b by linarith)]⟩
                                                    · exact ⟨(20825000/156943889:ℝ), (155556111/156943889:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (2777/4096:ℝ) by linarith) (show (0:ℝ) ≤ (5555/8192:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-3191/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-1595/4096:ℝ) - b by linarith)]⟩
                                                  · rcases le_or_gt b (-3191/8192:ℝ) with h122 | h122
                                                    · exact ⟨(27040/34961:ℝ), (-22161/34961:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5555/8192:ℝ) by linarith) (show (0:ℝ) ≤ (1389/2048:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-399/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-3191/8192:ℝ) - b by linarith)]⟩
                                                    · rcases le_or_gt a (11111/16384:ℝ) with h123 | h123
                                                      · exact ⟨(20825000/156943889:ℝ), (155556111/156943889:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (5555/8192:ℝ) by linarith) (show (0:ℝ) ≤ (11111/16384:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-3191/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-1595/4096:ℝ) - b by linarith)]⟩
                                                      · rcases le_or_gt b (-6381/16384:ℝ) with h124 | h124
                                                        · exact ⟨(105490000/136281401:ℝ), (-86281401/136281401:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11111/16384:ℝ) by linarith) (show (0:ℝ) ≤ (1389/2048:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-3191/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-6381/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(83350000/627778889:ℝ), (622221111/627778889:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11111/16384:ℝ) by linarith) (show (0:ℝ) ≤ (1389/2048:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6381/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-1595/4096:ℝ) - b by linarith)]⟩
                                                · exact ⟨(83350000/627778889:ℝ), (622221111/627778889:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (2777/4096:ℝ) by linarith) (show (0:ℝ) ≤ (1389/2048:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-1595/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-797/2048:ℝ) - b by linarith)]⟩
                                            · exact ⟨(83450000/627785561:ℝ), (622214439/627785561:ℝ), by norm_num, by
                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (347/512:ℝ) by linarith) (show (0:ℝ) ≤ (1389/2048:ℝ) - a by linarith),
                                                  mul_nonneg (show (0:ℝ) ≤ b - (-797/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-199/512:ℝ) - b by linarith)]⟩
                                          · rcases le_or_gt b (-797/2048:ℝ) with h125 | h125
                                            · rcases le_or_gt a (2779/4096:ℝ) with h126 | h126
                                              · rcases le_or_gt b (-1595/4096:ℝ) with h127 | h127
                                                · exact ⟨(4214000/5439449:ℝ), (-3439449/5439449:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (1389/2048:ℝ) by linarith) (show (0:ℝ) ≤ (2779/4096:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-399/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-1595/4096:ℝ) - b by linarith)]⟩
                                                · rcases le_or_gt a (5557/8192:ℝ) with h128 | h128
                                                  · rcases le_or_gt b (-3189/8192:ℝ) with h129 | h129
                                                    · rcases le_or_gt a (11113/16384:ℝ) with h130 | h130
                                                      · exact ⟨(5212500/39236389:ℝ), (38888611/39236389:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (1389/2048:ℝ) by linarith) (show (0:ℝ) ≤ (11113/16384:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-1595/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-3189/8192:ℝ) - b by linarith)]⟩
                                                      · rcases le_or_gt b (-6379/16384:ℝ) with h131 | h131
                                                        · exact ⟨(105210000/135691441:ℝ), (-85691441/135691441:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11113/16384:ℝ) by linarith) (show (0:ℝ) ≤ (5557/8192:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-1595/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-6379/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(5212500/39236389:ℝ), (38888611/39236389:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11113/16384:ℝ) by linarith) (show (0:ℝ) ≤ (5557/8192:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6379/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-3189/8192:ℝ) - b by linarith)]⟩
                                                    · exact ⟨(83450000/627785561:ℝ), (622214439/627785561:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (1389/2048:ℝ) by linarith) (show (0:ℝ) ≤ (5557/8192:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-3189/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-797/2048:ℝ) - b by linarith)]⟩
                                                  · rcases le_or_gt b (-3189/8192:ℝ) with h132 | h132
                                                    · exact ⟨(420260000/541546169:ℝ), (-341546169/541546169:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5557/8192:ℝ) by linarith) (show (0:ℝ) ≤ (2779/4096:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-1595/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-3189/8192:ℝ) - b by linarith)]⟩
                                                    · rcases le_or_gt a (11115/16384:ℝ) with h133 | h133
                                                      · exact ⟨(83450000/627785561:ℝ), (622214439/627785561:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (5557/8192:ℝ) by linarith) (show (0:ℝ) ≤ (11115/16384:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-3189/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-797/2048:ℝ) - b by linarith)]⟩
                                                      · rcases le_or_gt b (-6377/16384:ℝ) with h134 | h134
                                                        · exact ⟨(6557500/8442629:ℝ), (-5317629/8442629:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11115/16384:ℝ) by linarith) (show (0:ℝ) ≤ (2779/4096:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-3189/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-6377/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(835000/6277889:ℝ), (6222111/6277889:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11115/16384:ℝ) by linarith) (show (0:ℝ) ≤ (2779/4096:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6377/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-797/2048:ℝ) - b by linarith)]⟩
                                              · exact ⟨(16764000/21564481:ℝ), (-13564481/21564481:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (2779/4096:ℝ) by linarith) (show (0:ℝ) ≤ (695/1024:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-399/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-797/2048:ℝ) - b by linarith)]⟩
                                            · rcases le_or_gt a (2779/4096:ℝ) with h135 | h135
                                              · exact ⟨(835000/6277889:ℝ), (6222111/6277889:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (1389/2048:ℝ) by linarith) (show (0:ℝ) ≤ (2779/4096:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-797/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-199/512:ℝ) - b by linarith)]⟩
                                              · rcases le_or_gt b (-1593/4096:ℝ) with h136 | h136
                                                · rcases le_or_gt a (5559/8192:ℝ) with h137 | h137
                                                  · rcases le_or_gt b (-3187/8192:ℝ) with h138 | h138
                                                    · rcases le_or_gt a (11117/16384:ℝ) with h139 | h139
                                                      · exact ⟨(83550000/627792241:ℝ), (622207759/627792241:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (2779/4096:ℝ) by linarith) (show (0:ℝ) ≤ (11117/16384:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-797/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-3187/8192:ℝ) - b by linarith)]⟩
                                                      · rcases le_or_gt b (-6375/16384:ℝ) with h140 | h140
                                                        · exact ⟨(669600/860569:ℝ), (-540569/860569:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11117/16384:ℝ) by linarith) (show (0:ℝ) ≤ (5559/8192:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-797/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-6375/16384:ℝ) - b by linarith)]⟩
                                                        · rcases le_or_gt a (22235/32768:ℝ) with h141 | h141
                                                          · exact ⟨(83550000/627792241:ℝ), (622207759/627792241:ℝ), by norm_num, by
                                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (11117/16384:ℝ) by linarith) (show (0:ℝ) ≤ (22235/32768:ℝ) - a by linarith),
                                                                mul_nonneg (show (0:ℝ) ≤ b - (-6375/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-3187/8192:ℝ) - b by linarith)]⟩
                                                          · rcases le_or_gt b (-12749/32768:ℝ) with h142 | h142
                                                            · exact ⟨(4182000/5372281:ℝ), (-3372281/5372281:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22235/32768:ℝ) by linarith) (show (0:ℝ) ≤ (5559/8192:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-6375/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-12749/32768:ℝ) - b by linarith)]⟩
                                                            · exact ⟨(653125/4904653:ℝ), (4860972/4904653:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22235/32768:ℝ) by linarith) (show (0:ℝ) ≤ (5559/8192:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-12749/32768:ℝ) by linarith) (show (0:ℝ) ≤ (-3187/8192:ℝ) - b by linarith)]⟩
                                                    · exact ⟨(653125/4904653:ℝ), (4860972/4904653:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (2779/4096:ℝ) by linarith) (show (0:ℝ) ≤ (5559/8192:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-3187/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-1593/4096:ℝ) - b by linarith)]⟩
                                                  · rcases le_or_gt b (-3187/8192:ℝ) with h143 | h143
                                                    · exact ⟨(16716000/21464041:ℝ), (-13464041/21464041:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5559/8192:ℝ) by linarith) (show (0:ℝ) ≤ (695/1024:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-797/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-3187/8192:ℝ) - b by linarith)]⟩
                                                    · rcases le_or_gt a (11119/16384:ℝ) with h144 | h144
                                                      · rcases le_or_gt b (-6373/16384:ℝ) with h145 | h145
                                                        · rcases le_or_gt a (22237/32768:ℝ) with h146 | h146
                                                          · exact ⟨(653125/4904653:ℝ), (4860972/4904653:ℝ), by norm_num, by
                                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (5559/8192:ℝ) by linarith) (show (0:ℝ) ≤ (22237/32768:ℝ) - a by linarith),
                                                                mul_nonneg (show (0:ℝ) ≤ b - (-3187/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-6373/16384:ℝ) - b by linarith)]⟩
                                                          · rcases le_or_gt b (-12747/32768:ℝ) with h147 | h147
                                                            · exact ⟨(32625/41873:ℝ), (-26248/41873:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22237/32768:ℝ) by linarith) (show (0:ℝ) ≤ (11119/16384:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-3187/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-12747/32768:ℝ) - b by linarith)]⟩
                                                            · exact ⟨(653125/4904653:ℝ), (4860972/4904653:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22237/32768:ℝ) by linarith) (show (0:ℝ) ≤ (11119/16384:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-12747/32768:ℝ) by linarith) (show (0:ℝ) ≤ (-6373/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(83650000/627798929:ℝ), (622201071/627798929:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (5559/8192:ℝ) by linarith) (show (0:ℝ) ≤ (11119/16384:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6373/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-1593/4096:ℝ) - b by linarith)]⟩
                                                      · rcases le_or_gt b (-6373/16384:ℝ) with h148 | h148
                                                        · exact ⟨(16692000/21413929:ℝ), (-13413929/21413929:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11119/16384:ℝ) by linarith) (show (0:ℝ) ≤ (695/1024:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-3187/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-6373/16384:ℝ) - b by linarith)]⟩
                                                        · rcases le_or_gt a (22239/32768:ℝ) with h149 | h149
                                                          · exact ⟨(83650000/627798929:ℝ), (622201071/627798929:ℝ), by norm_num, by
                                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (11119/16384:ℝ) by linarith) (show (0:ℝ) ≤ (22239/32768:ℝ) - a by linarith),
                                                                mul_nonneg (show (0:ℝ) ≤ b - (-6373/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-1593/4096:ℝ) - b by linarith)]⟩
                                                          · rcases le_or_gt b (-12745/32768:ℝ) with h150 | h150
                                                            · exact ⟨(166800/213889:ℝ), (-133889/213889:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22239/32768:ℝ) by linarith) (show (0:ℝ) ≤ (695/1024:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-6373/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-12745/32768:ℝ) - b by linarith)]⟩
                                                            · exact ⟨(83650000/627798929:ℝ), (622201071/627798929:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22239/32768:ℝ) by linarith) (show (0:ℝ) ≤ (695/1024:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-12745/32768:ℝ) by linarith) (show (0:ℝ) ≤ (-1593/4096:ℝ) - b by linarith)]⟩
                                                · exact ⟨(83650000/627798929:ℝ), (622201071/627798929:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (2779/4096:ℝ) by linarith) (show (0:ℝ) ≤ (695/1024:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-1593/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-199/512:ℝ) - b by linarith)]⟩
                                      · rcases le_or_gt b (-399/1024:ℝ) with h151 | h151
                                        · exact ⟨(104630000/134474369:ℝ), (-84474369/134474369:ℝ), by norm_num, by
                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (695/1024:ℝ) by linarith) (show (0:ℝ) ≤ (87/128:ℝ) - a by linarith),
                                              mul_nonneg (show (0:ℝ) ≤ b - (-25/64:ℝ) by linarith) (show (0:ℝ) ≤ (-399/1024:ℝ) - b by linarith)]⟩
                                        · rcases le_or_gt a (1391/2048:ℝ) with h152 | h152
                                          · rcases le_or_gt b (-797/2048:ℝ) with h153 | h153
                                            · exact ⟨(104330000/133847489:ℝ), (-83847489/133847489:ℝ), by norm_num, by
                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (695/1024:ℝ) by linarith) (show (0:ℝ) ≤ (1391/2048:ℝ) - a by linarith),
                                                  mul_nonneg (show (0:ℝ) ≤ b - (-399/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-797/2048:ℝ) - b by linarith)]⟩
                                            · rcases le_or_gt a (2781/4096:ℝ) with h154 | h154
                                              · rcases le_or_gt b (-1593/4096:ℝ) with h155 | h155
                                                · exact ⟨(16668000/21363889:ℝ), (-13363889/21363889:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (695/1024:ℝ) by linarith) (show (0:ℝ) ≤ (2781/4096:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-797/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-1593/4096:ℝ) - b by linarith)]⟩
                                                · rcases le_or_gt a (5561/8192:ℝ) with h156 | h156
                                                  · rcases le_or_gt b (-3185/8192:ℝ) with h157 | h157
                                                    · rcases le_or_gt a (11121/16384:ℝ) with h158 | h158
                                                      · rcases le_or_gt b (-6371/16384:ℝ) with h159 | h159
                                                        · rcases le_or_gt a (22241/32768:ℝ) with h160 | h160
                                                          · exact ⟨(20925000/156950569:ℝ), (155549431/156950569:ℝ), by norm_num, by
                                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (695/1024:ℝ) by linarith) (show (0:ℝ) ≤ (22241/32768:ℝ) - a by linarith),
                                                                mul_nonneg (show (0:ℝ) ≤ b - (-1593/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-6371/16384:ℝ) - b by linarith)]⟩
                                                          · rcases le_or_gt b (-12743/32768:ℝ) with h161 | h161
                                                            · exact ⟨(416380000/533430761:ℝ), (-333430761/533430761:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22241/32768:ℝ) by linarith) (show (0:ℝ) ≤ (11121/16384:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-1593/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-12743/32768:ℝ) - b by linarith)]⟩
                                                            · exact ⟨(20925000/156950569:ℝ), (155549431/156950569:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22241/32768:ℝ) by linarith) (show (0:ℝ) ≤ (11121/16384:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-12743/32768:ℝ) by linarith) (show (0:ℝ) ≤ (-6371/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(20925000/156950569:ℝ), (155549431/156950569:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (695/1024:ℝ) by linarith) (show (0:ℝ) ≤ (11121/16384:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6371/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-3185/8192:ℝ) - b by linarith)]⟩
                                                      · rcases le_or_gt b (-6371/16384:ℝ) with h162 | h162
                                                        · exact ⟨(26005000/33300401:ℝ), (-20800401/33300401:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11121/16384:ℝ) by linarith) (show (0:ℝ) ≤ (5561/8192:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-1593/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-6371/16384:ℝ) - b by linarith)]⟩
                                                        · rcases le_or_gt a (22243/32768:ℝ) with h163 | h163
                                                          · exact ⟨(20925000/156950569:ℝ), (155549431/156950569:ℝ), by norm_num, by
                                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (11121/16384:ℝ) by linarith) (show (0:ℝ) ≤ (22243/32768:ℝ) - a by linarith),
                                                                mul_nonneg (show (0:ℝ) ≤ b - (-6371/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-3185/8192:ℝ) - b by linarith)]⟩
                                                          · rcases le_or_gt b (-12741/32768:ℝ) with h164 | h164
                                                            · exact ⟨(25985000/33258809:ℝ), (-20758809/33258809:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22243/32768:ℝ) by linarith) (show (0:ℝ) ≤ (5561/8192:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-6371/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-12741/32768:ℝ) - b by linarith)]⟩
                                                            · exact ⟨(134000/1004489:ℝ), (995511/1004489:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22243/32768:ℝ) by linarith) (show (0:ℝ) ≤ (5561/8192:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-12741/32768:ℝ) by linarith) (show (0:ℝ) ≤ (-3185/8192:ℝ) - b by linarith)]⟩
                                                    · exact ⟨(134000/1004489:ℝ), (995511/1004489:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (695/1024:ℝ) by linarith) (show (0:ℝ) ≤ (5561/8192:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-3185/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-199/512:ℝ) - b by linarith)]⟩
                                                  · rcases le_or_gt b (-3185/8192:ℝ) with h165 | h165
                                                    · exact ⟨(415460000/531517529:ℝ), (-331517529/531517529:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5561/8192:ℝ) by linarith) (show (0:ℝ) ≤ (2781/4096:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-1593/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-3185/8192:ℝ) - b by linarith)]⟩
                                                    · rcases le_or_gt a (11123/16384:ℝ) with h166 | h166
                                                      · rcases le_or_gt b (-6369/16384:ℝ) with h167 | h167
                                                        · rcases le_or_gt a (22245/32768:ℝ) with h168 | h168
                                                          · exact ⟨(134000/1004489:ℝ), (995511/1004489:ℝ), by norm_num, by
                                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (5561/8192:ℝ) by linarith) (show (0:ℝ) ≤ (22245/32768:ℝ) - a by linarith),
                                                                mul_nonneg (show (0:ℝ) ≤ b - (-3185/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-6369/16384:ℝ) - b by linarith)]⟩
                                                          · rcases le_or_gt b (-12739/32768:ℝ) with h169 | h169
                                                            · exact ⟨(415140000/530853049:ℝ), (-330853049/530853049:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22245/32768:ℝ) by linarith) (show (0:ℝ) ≤ (11123/16384:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-3185/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-12739/32768:ℝ) - b by linarith)]⟩
                                                            · exact ⟨(134000/1004489:ℝ), (995511/1004489:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22245/32768:ℝ) by linarith) (show (0:ℝ) ≤ (11123/16384:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-12739/32768:ℝ) by linarith) (show (0:ℝ) ≤ (-6369/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(5237500/39238061:ℝ), (38886939/39238061:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (5561/8192:ℝ) by linarith) (show (0:ℝ) ≤ (11123/16384:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6369/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-199/512:ℝ) - b by linarith)]⟩
                                                      · rcases le_or_gt b (-6369/16384:ℝ) with h170 | h170
                                                        · exact ⟨(414820000/530189081:ℝ), (-330189081/530189081:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11123/16384:ℝ) by linarith) (show (0:ℝ) ≤ (2781/4096:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-3185/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-6369/16384:ℝ) - b by linarith)]⟩
                                                        · rcases le_or_gt a (22247/32768:ℝ) with h171 | h171
                                                          · exact ⟨(5237500/39238061:ℝ), (38886939/39238061:ℝ), by norm_num, by
                                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (11123/16384:ℝ) by linarith) (show (0:ℝ) ≤ (22247/32768:ℝ) - a by linarith),
                                                                mul_nonneg (show (0:ℝ) ≤ b - (-6369/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-199/512:ℝ) - b by linarith)]⟩
                                                          · rcases le_or_gt b (-12737/32768:ℝ) with h172 | h172
                                                            · exact ⟨(103630000/132391769:ℝ), (-82391769/132391769:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22247/32768:ℝ) by linarith) (show (0:ℝ) ≤ (2781/4096:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-6369/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-12737/32768:ℝ) - b by linarith)]⟩
                                                            · exact ⟨(5237500/39238061:ℝ), (38886939/39238061:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22247/32768:ℝ) by linarith) (show (0:ℝ) ≤ (2781/4096:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-12737/32768:ℝ) by linarith) (show (0:ℝ) ≤ (-199/512:ℝ) - b by linarith)]⟩
                                              · exact ⟨(4142000/5289041:ℝ), (-3289041/5289041:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (2781/4096:ℝ) by linarith) (show (0:ℝ) ≤ (1391/2048:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-797/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-199/512:ℝ) - b by linarith)]⟩
                                          · exact ⟨(412340000/525060689:ℝ), (-325060689/525060689:ℝ), by norm_num, by
                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (1391/2048:ℝ) by linarith) (show (0:ℝ) ≤ (87/128:ℝ) - a by linarith),
                                                mul_nonneg (show (0:ℝ) ≤ b - (-399/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-199/512:ℝ) - b by linarith)]⟩
                                    · rcases le_or_gt a (695/1024:ℝ) with h173 | h173
                                      · exact ⟨(134000/1004489:ℝ), (995511/1004489:ℝ), by norm_num, by
                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (347/512:ℝ) by linarith) (show (0:ℝ) ≤ (695/1024:ℝ) - a by linarith),
                                            mul_nonneg (show (0:ℝ) ≤ b - (-199/512:ℝ) by linarith) (show (0:ℝ) ≤ (-99/256:ℝ) - b by linarith)]⟩
                                      · rcases le_or_gt b (-397/1024:ℝ) with h174 | h174
                                        · rcases le_or_gt a (1391/2048:ℝ) with h175 | h175
                                          · rcases le_or_gt b (-795/2048:ℝ) with h176 | h176
                                            · rcases le_or_gt a (2781/4096:ℝ) with h177 | h177
                                              · exact ⟨(5237500/39238061:ℝ), (38886939/39238061:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (695/1024:ℝ) by linarith) (show (0:ℝ) ≤ (2781/4096:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-199/512:ℝ) by linarith) (show (0:ℝ) ≤ (-795/2048:ℝ) - b by linarith)]⟩
                                              · rcases le_or_gt b (-1591/4096:ℝ) with h178 | h178
                                                · rcases le_or_gt a (5563/8192:ℝ) with h179 | h179
                                                  · rcases le_or_gt b (-3183/8192:ℝ) with h180 | h180
                                                    · rcases le_or_gt a (11125/16384:ℝ) with h181 | h181
                                                      · rcases le_or_gt b (-6367/16384:ℝ) with h182 | h182
                                                        · rcases le_or_gt a (22249/32768:ℝ) with h183 | h183
                                                          · exact ⟨(83850000/627812329:ℝ), (622187671/627812329:ℝ), by norm_num, by
                                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (2781/4096:ℝ) by linarith) (show (0:ℝ) ≤ (22249/32768:ℝ) - a by linarith),
                                                                mul_nonneg (show (0:ℝ) ≤ b - (-199/512:ℝ) by linarith) (show (0:ℝ) ≤ (-6367/16384:ℝ) - b by linarith)]⟩
                                                          · rcases le_or_gt b (-12735/32768:ℝ) with h184 | h184
                                                            · exact ⟨(103470000/132060409:ℝ), (-82060409/132060409:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22249/32768:ℝ) by linarith) (show (0:ℝ) ≤ (11125/16384:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-199/512:ℝ) by linarith) (show (0:ℝ) ≤ (-12735/32768:ℝ) - b by linarith)]⟩
                                                            · exact ⟨(83850000/627812329:ℝ), (622187671/627812329:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22249/32768:ℝ) by linarith) (show (0:ℝ) ≤ (11125/16384:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-12735/32768:ℝ) by linarith) (show (0:ℝ) ≤ (-6367/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(83850000/627812329:ℝ), (622187671/627812329:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (2781/4096:ℝ) by linarith) (show (0:ℝ) ≤ (11125/16384:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6367/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-3183/8192:ℝ) - b by linarith)]⟩
                                                      · rcases le_or_gt b (-6367/16384:ℝ) with h185 | h185
                                                        · exact ⟨(103390000/131894921:ℝ), (-81894921/131894921:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11125/16384:ℝ) by linarith) (show (0:ℝ) ≤ (5563/8192:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-199/512:ℝ) by linarith) (show (0:ℝ) ≤ (-6367/16384:ℝ) - b by linarith)]⟩
                                                        · rcases le_or_gt a (22251/32768:ℝ) with h186 | h186
                                                          · exact ⟨(83850000/627812329:ℝ), (622187671/627812329:ℝ), by norm_num, by
                                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (11125/16384:ℝ) by linarith) (show (0:ℝ) ≤ (22251/32768:ℝ) - a by linarith),
                                                                mul_nonneg (show (0:ℝ) ≤ b - (-6367/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-3183/8192:ℝ) - b by linarith)]⟩
                                                          · rcases le_or_gt b (-12733/32768:ℝ) with h187 | h187
                                                            · exact ⟨(103310000/131729561:ℝ), (-81729561/131729561:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22251/32768:ℝ) by linarith) (show (0:ℝ) ≤ (5563/8192:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-6367/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-12733/32768:ℝ) - b by linarith)]⟩
                                                            · exact ⟨(20975000/156953921:ℝ), (155546079/156953921:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22251/32768:ℝ) by linarith) (show (0:ℝ) ≤ (5563/8192:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-12733/32768:ℝ) by linarith) (show (0:ℝ) ≤ (-3183/8192:ℝ) - b by linarith)]⟩
                                                    · exact ⟨(20975000/156953921:ℝ), (155546079/156953921:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (2781/4096:ℝ) by linarith) (show (0:ℝ) ≤ (5563/8192:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-3183/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-1591/4096:ℝ) - b by linarith)]⟩
                                                  · rcases le_or_gt b (-3183/8192:ℝ) with h188 | h188
                                                    · exact ⟨(103230000/131564329:ℝ), (-81564329/131564329:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5563/8192:ℝ) by linarith) (show (0:ℝ) ≤ (1391/2048:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-199/512:ℝ) by linarith) (show (0:ℝ) ≤ (-3183/8192:ℝ) - b by linarith)]⟩
                                                    · rcases le_or_gt a (11127/16384:ℝ) with h189 | h189
                                                      · rcases le_or_gt b (-6365/16384:ℝ) with h190 | h190
                                                        · rcases le_or_gt a (22253/32768:ℝ) with h191 | h191
                                                          · exact ⟨(20975000/156953921:ℝ), (155546079/156953921:ℝ), by norm_num, by
                                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (5563/8192:ℝ) by linarith) (show (0:ℝ) ≤ (22253/32768:ℝ) - a by linarith),
                                                                mul_nonneg (show (0:ℝ) ≤ b - (-3183/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-6365/16384:ℝ) - b by linarith)]⟩
                                                          · rcases le_or_gt b (-12731/32768:ℝ) with h192 | h192
                                                            · exact ⟨(4126000/5255969:ℝ), (-3255969/5255969:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22253/32768:ℝ) by linarith) (show (0:ℝ) ≤ (11127/16384:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-3183/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-12731/32768:ℝ) - b by linarith)]⟩
                                                            · exact ⟨(20975000/156953921:ℝ), (155546079/156953921:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (22253/32768:ℝ) by linarith) (show (0:ℝ) ≤ (11127/16384:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-12731/32768:ℝ) by linarith) (show (0:ℝ) ≤ (-6365/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(83950000/627819041:ℝ), (622180959/627819041:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (5563/8192:ℝ) by linarith) (show (0:ℝ) ≤ (11127/16384:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6365/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-1591/4096:ℝ) - b by linarith)]⟩
                                                      · rcases le_or_gt b (-6365/16384:ℝ) with h193 | h193
                                                        · exact ⟨(103070000/131234249:ℝ), (-81234249/131234249:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11127/16384:ℝ) by linarith) (show (0:ℝ) ≤ (1391/2048:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-3183/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-6365/16384:ℝ) - b by linarith)]⟩
                                                        · rcases le_or_gt a (22255/32768:ℝ) with h194 | h194
                                                          · exact ⟨(83950000/627819041:ℝ), (622180959/627819041:ℝ), by norm_num, by
                                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (11127/16384:ℝ) by linarith) (show (0:ℝ) ≤ (22255/32768:ℝ) - a by linarith),
                                                                mul_nonneg (show (0:ℝ) ≤ b - (-6365/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-1591/4096:ℝ) - b by linarith)]⟩
                                                          · exact ⟨(411860000/524071649:ℝ), (-324071649/524071649:ℝ), by norm_num, by
                                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (22255/32768:ℝ) by linarith) (show (0:ℝ) ≤ (1391/2048:ℝ) - a by linarith),
                                                                mul_nonneg (show (0:ℝ) ≤ b - (-6365/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-1591/4096:ℝ) - b by linarith)]⟩
                                                · exact ⟨(83950000/627819041:ℝ), (622180959/627819041:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (2781/4096:ℝ) by linarith) (show (0:ℝ) ≤ (1391/2048:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-1591/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-795/2048:ℝ) - b by linarith)]⟩
                                            · exact ⟨(84050000/627825761:ℝ), (622174239/627825761:ℝ), by norm_num, by
                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (695/1024:ℝ) by linarith) (show (0:ℝ) ≤ (1391/2048:ℝ) - a by linarith),
                                                  mul_nonneg (show (0:ℝ) ≤ b - (-795/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-397/1024:ℝ) - b by linarith)]⟩
                                          · rcases le_or_gt b (-795/2048:ℝ) with h195 | h195
                                            · rcases le_or_gt a (2783/4096:ℝ) with h196 | h196
                                              · rcases le_or_gt b (-1591/4096:ℝ) with h197 | h197
                                                · exact ⟨(411620000/523577561:ℝ), (-323577561/523577561:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (1391/2048:ℝ) by linarith) (show (0:ℝ) ≤ (2783/4096:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-199/512:ℝ) by linarith) (show (0:ℝ) ≤ (-1591/4096:ℝ) - b by linarith)]⟩
                                                · rcases le_or_gt a (5565/8192:ℝ) with h198 | h198
                                                  · rcases le_or_gt b (-3181/8192:ℝ) with h199 | h199
                                                    · rcases le_or_gt a (11129/16384:ℝ) with h200 | h200
                                                      · rcases le_or_gt b (-6363/16384:ℝ) with h201 | h201
                                                        · rcases le_or_gt a (22257/32768:ℝ) with h202 | h202
                                                          · rcases le_or_gt b (-12727/32768:ℝ) with h203 | h203
                                                            · exact ⟨(1607500/2044421:ℝ), (-1263171/2044421:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (1391/2048:ℝ) by linarith) (show (0:ℝ) ≤ (22257/32768:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-1591/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-12727/32768:ℝ) - b by linarith)]⟩
                                                            · exact ⟨(52500/392389:ℝ), (388861/392389:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (1391/2048:ℝ) by linarith) (show (0:ℝ) ≤ (22257/32768:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-12727/32768:ℝ) by linarith) (show (0:ℝ) ≤ (-6363/16384:ℝ) - b by linarith)]⟩
                                                          · exact ⟨(32125/40837:ℝ), (-25212/40837:ℝ), by norm_num, by
                                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (22257/32768:ℝ) by linarith) (show (0:ℝ) ≤ (11129/16384:ℝ) - a by linarith),
                                                                mul_nonneg (show (0:ℝ) ≤ b - (-1591/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-6363/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(52500/392389:ℝ), (388861/392389:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (1391/2048:ℝ) by linarith) (show (0:ℝ) ≤ (11129/16384:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6363/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-3181/8192:ℝ) - b by linarith)]⟩
                                                      · rcases le_or_gt b (-6363/16384:ℝ) with h204 | h204
                                                        · exact ⟨(25685000/32638769:ℝ), (-20138769/32638769:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11129/16384:ℝ) by linarith) (show (0:ℝ) ≤ (5565/8192:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-1591/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-6363/16384:ℝ) - b by linarith)]⟩
                                                        · rcases le_or_gt a (22259/32768:ℝ) with h205 | h205
                                                          · rcases le_or_gt b (-12725/32768:ℝ) with h206 | h206
                                                            · exact ⟨(410860000/522014849:ℝ), (-322014849/522014849:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (11129/16384:ℝ) by linarith) (show (0:ℝ) ≤ (22259/32768:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-6363/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-12725/32768:ℝ) - b by linarith)]⟩
                                                            · exact ⟨(52500/392389:ℝ), (388861/392389:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (11129/16384:ℝ) by linarith) (show (0:ℝ) ≤ (22259/32768:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-12725/32768:ℝ) by linarith) (show (0:ℝ) ≤ (-3181/8192:ℝ) - b by linarith)]⟩
                                                          · exact ⟨(410540000/521357729:ℝ), (-321357729/521357729:ℝ), by norm_num, by
                                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (22259/32768:ℝ) by linarith) (show (0:ℝ) ≤ (5565/8192:ℝ) - a by linarith),
                                                                mul_nonneg (show (0:ℝ) ≤ b - (-6363/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-3181/8192:ℝ) - b by linarith)]⟩
                                                    · exact ⟨(84050000/627825761:ℝ), (622174239/627825761:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (1391/2048:ℝ) by linarith) (show (0:ℝ) ≤ (5565/8192:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-3181/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-795/2048:ℝ) - b by linarith)]⟩
                                                  · rcases le_or_gt b (-3181/8192:ℝ) with h207 | h207
                                                    · exact ⟨(16412000/20834609:ℝ), (-12834609/20834609:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5565/8192:ℝ) by linarith) (show (0:ℝ) ≤ (2783/4096:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-1591/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-3181/8192:ℝ) - b by linarith)]⟩
                                                    · rcases le_or_gt a (11131/16384:ℝ) with h208 | h208
                                                      · rcases le_or_gt b (-6361/16384:ℝ) with h209 | h209
                                                        · rcases le_or_gt a (22261/32768:ℝ) with h210 | h210
                                                          · rcases le_or_gt b (-12723/32768:ℝ) with h211 | h211
                                                            · exact ⟨(4102000/5206601:ℝ), (-3206601/5206601:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (5565/8192:ℝ) by linarith) (show (0:ℝ) ≤ (22261/32768:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-3181/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-12723/32768:ℝ) - b by linarith)]⟩
                                                            · exact ⟨(84050000/627825761:ℝ), (622174239/627825761:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (5565/8192:ℝ) by linarith) (show (0:ℝ) ≤ (22261/32768:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-12723/32768:ℝ) by linarith) (show (0:ℝ) ≤ (-6361/16384:ℝ) - b by linarith)]⟩
                                                          · exact ⟨(409860000/519963049:ℝ), (-319963049/519963049:ℝ), by norm_num, by
                                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (22261/32768:ℝ) by linarith) (show (0:ℝ) ≤ (11131/16384:ℝ) - a by linarith),
                                                                mul_nonneg (show (0:ℝ) ≤ b - (-3181/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-6361/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(21025000/156957281:ℝ), (155542719/156957281:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (5565/8192:ℝ) by linarith) (show (0:ℝ) ≤ (11131/16384:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6361/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-795/2048:ℝ) - b by linarith)]⟩
                                                      · rcases le_or_gt b (-6361/16384:ℝ) with h212 | h212
                                                        · exact ⟨(409620000/519471361:ℝ), (-319471361/519471361:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11131/16384:ℝ) by linarith) (show (0:ℝ) ≤ (2783/4096:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-3181/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-6361/16384:ℝ) - b by linarith)]⟩
                                                        · rcases le_or_gt a (22263/32768:ℝ) with h213 | h213
                                                          · rcases le_or_gt b (-12721/32768:ℝ) with h214 | h214
                                                            · exact ⟨(409540000/519307529:ℝ), (-319307529/519307529:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (11131/16384:ℝ) by linarith) (show (0:ℝ) ≤ (22263/32768:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-6361/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-12721/32768:ℝ) - b by linarith)]⟩
                                                            · exact ⟨(21025000/156957281:ℝ), (155542719/156957281:ℝ), by norm_num, by
                                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (11131/16384:ℝ) by linarith) (show (0:ℝ) ≤ (22263/32768:ℝ) - a by linarith),
                                                                  mul_nonneg (show (0:ℝ) ≤ b - (-12721/32768:ℝ) by linarith) (show (0:ℝ) ≤ (-795/2048:ℝ) - b by linarith)]⟩
                                                          · exact ⟨(1023000/1296529:ℝ), (-796529/1296529:ℝ), by norm_num, by
                                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (22263/32768:ℝ) by linarith) (show (0:ℝ) ≤ (2783/4096:ℝ) - a by linarith),
                                                                mul_nonneg (show (0:ℝ) ≤ b - (-6361/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-795/2048:ℝ) - b by linarith)]⟩
                                              · exact ⟨(1597500/2023909:ℝ), (-1242659/2023909:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (2783/4096:ℝ) by linarith) (show (0:ℝ) ≤ (87/128:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-199/512:ℝ) by linarith) (show (0:ℝ) ≤ (-795/2048:ℝ) - b by linarith)]⟩
                                            · rcases le_or_gt a (2783/4096:ℝ) with h215 | h215
                                              · exact ⟨(21025000/156957281:ℝ), (155542719/156957281:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (1391/2048:ℝ) by linarith) (show (0:ℝ) ≤ (2783/4096:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-795/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-397/1024:ℝ) - b by linarith)]⟩
                                              · rcases le_or_gt b (-1589/4096:ℝ) with h216 | h216
                                                · rcases le_or_gt a (5567/8192:ℝ) with h217 | h217
                                                  · rcases le_or_gt b (-3179/8192:ℝ) with h218 | h218
                                                    · rcases le_or_gt a (11133/16384:ℝ) with h219 | h219
                                                      · rcases le_or_gt b (-6359/16384:ℝ) with h220 | h220
                                                        · exact ⟨(102190000/129427961:ℝ), (-79427961/129427961:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (2783/4096:ℝ) by linarith) (show (0:ℝ) ≤ (11133/16384:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-795/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-6359/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(84150000/627832489:ℝ), (622167511/627832489:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (2783/4096:ℝ) by linarith) (show (0:ℝ) ≤ (11133/16384:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6359/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-3179/8192:ℝ) - b by linarith)]⟩
                                                      · exact ⟨(25505000/32270201:ℝ), (-19770201/32270201:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (11133/16384:ℝ) by linarith) (show (0:ℝ) ≤ (5567/8192:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-795/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-3179/8192:ℝ) - b by linarith)]⟩
                                                    · exact ⟨(5262500/39239741:ℝ), (38885259/39239741:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (2783/4096:ℝ) by linarith) (show (0:ℝ) ≤ (5567/8192:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-3179/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-1589/4096:ℝ) - b by linarith)]⟩
                                                  · rcases le_or_gt b (-3179/8192:ℝ) with h221 | h221
                                                    · exact ⟨(26080/32969:ℝ), (-20169/32969:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5567/8192:ℝ) by linarith) (show (0:ℝ) ≤ (87/128:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-795/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-3179/8192:ℝ) - b by linarith)]⟩
                                                    · rcases le_or_gt a (11135/16384:ℝ) with h222 | h222
                                                      · rcases le_or_gt b (-6357/16384:ℝ) with h223 | h223
                                                        · exact ⟨(26080/32969:ℝ), (-20169/32969:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (5567/8192:ℝ) by linarith) (show (0:ℝ) ≤ (11135/16384:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-3179/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-6357/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(3370000/25113569:ℝ), (24886431/25113569:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (5567/8192:ℝ) by linarith) (show (0:ℝ) ≤ (11135/16384:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6357/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-1589/4096:ℝ) - b by linarith)]⟩
                                                      · exact ⟨(650400/820969:ℝ), (-500969/820969:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (11135/16384:ℝ) by linarith) (show (0:ℝ) ≤ (87/128:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-3179/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-1589/4096:ℝ) - b by linarith)]⟩
                                                · exact ⟨(3370000/25113569:ℝ), (24886431/25113569:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (2783/4096:ℝ) by linarith) (show (0:ℝ) ≤ (87/128:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-1589/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-397/1024:ℝ) - b by linarith)]⟩
                                        · exact ⟨(84350000/627845969:ℝ), (622154031/627845969:ℝ), by norm_num, by
                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (695/1024:ℝ) by linarith) (show (0:ℝ) ≤ (87/128:ℝ) - a by linarith),
                                              mul_nonneg (show (0:ℝ) ≤ b - (-397/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-99/256:ℝ) - b by linarith)]⟩
                                · exact ⟨(84650000/627866249:ℝ), (622133751/627866249:ℝ), by norm_num, by
                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (173/256:ℝ) by linarith) (show (0:ℝ) ≤ (87/128:ℝ) - a by linarith),
                                      mul_nonneg (show (0:ℝ) ≤ b - (-99/256:ℝ) by linarith) (show (0:ℝ) ≤ (-49/128:ℝ) - b by linarith)]⟩
                            · exact ⟨(85850000/627948089:ℝ), (622051911/627948089:ℝ), by norm_num, by
                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (43/64:ℝ) by linarith) (show (0:ℝ) ≤ (87/128:ℝ) - a by linarith),
                                  mul_nonneg (show (0:ℝ) ≤ b - (-49/128:ℝ) by linarith) (show (0:ℝ) ≤ (-3/8:ℝ) - b by linarith)]⟩
                          · rcases le_or_gt b (-49/128:ℝ) with h224 | h224
                            · rcases le_or_gt a (175/256:ℝ) with h225 | h225
                              · rcases le_or_gt b (-99/256:ℝ) with h226 | h226
                                · rcases le_or_gt a (349/512:ℝ) with h227 | h227
                                  · rcases le_or_gt b (-199/512:ℝ) with h228 | h228
                                    · exact ⟨(408580000/517344041:ℝ), (-317344041/517344041:ℝ), by norm_num, by
                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (87/128:ℝ) by linarith) (show (0:ℝ) ≤ (349/512:ℝ) - a by linarith),
                                          mul_nonneg (show (0:ℝ) ≤ b - (-25/64:ℝ) by linarith) (show (0:ℝ) ≤ (-199/512:ℝ) - b by linarith)]⟩
                                    · rcases le_or_gt a (697/1024:ℝ) with h229 | h229
                                      · rcases le_or_gt b (-397/1024:ℝ) with h230 | h230
                                        · rcases le_or_gt a (1393/2048:ℝ) with h231 | h231
                                          · rcases le_or_gt b (-795/2048:ℝ) with h232 | h232
                                            · exact ⟨(162800/205649:ℝ), (-125649/205649:ℝ), by norm_num, by
                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (87/128:ℝ) by linarith) (show (0:ℝ) ≤ (1393/2048:ℝ) - a by linarith),
                                                  mul_nonneg (show (0:ℝ) ≤ b - (-199/512:ℝ) by linarith) (show (0:ℝ) ≤ (-795/2048:ℝ) - b by linarith)]⟩
                                            · rcases le_or_gt a (2785/4096:ℝ) with h233 | h233
                                              · rcases le_or_gt b (-1589/4096:ℝ) with h234 | h234
                                                · exact ⟨(40600/51209:ℝ), (-31209/51209:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (87/128:ℝ) by linarith) (show (0:ℝ) ≤ (2785/4096:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-795/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-1589/4096:ℝ) - b by linarith)]⟩
                                                · rcases le_or_gt a (5569/8192:ℝ) with h235 | h235
                                                  · rcases le_or_gt b (-3177/8192:ℝ) with h236 | h236
                                                    · rcases le_or_gt a (11137/16384:ℝ) with h237 | h237
                                                      · rcases le_or_gt b (-6355/16384:ℝ) with h238 | h238
                                                        · exact ⟨(40600/51209:ℝ), (-31209/51209:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (87/128:ℝ) by linarith) (show (0:ℝ) ≤ (11137/16384:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-1589/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-6355/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(21075000/156960649:ℝ), (155539351/156960649:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (87/128:ℝ) by linarith) (show (0:ℝ) ≤ (11137/16384:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6355/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-3177/8192:ℝ) - b by linarith)]⟩
                                                      · exact ⟨(648800/817721:ℝ), (-497721/817721:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (11137/16384:ℝ) by linarith) (show (0:ℝ) ≤ (5569/8192:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-1589/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-3177/8192:ℝ) - b by linarith)]⟩
                                                    · exact ⟨(84350000/627845969:ℝ), (622154031/627845969:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (87/128:ℝ) by linarith) (show (0:ℝ) ≤ (5569/8192:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-3177/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-397/1024:ℝ) - b by linarith)]⟩
                                                  · exact ⟨(647200/814481:ℝ), (-494481/814481:ℝ), by norm_num, by
                                                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (5569/8192:ℝ) by linarith) (show (0:ℝ) ≤ (2785/4096:ℝ) - a by linarith),
                                                        mul_nonneg (show (0:ℝ) ≤ b - (-1589/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-397/1024:ℝ) - b by linarith)]⟩
                                              · exact ⟨(645600/811249:ℝ), (-491249/811249:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (2785/4096:ℝ) by linarith) (show (0:ℝ) ≤ (1393/2048:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-795/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-397/1024:ℝ) - b by linarith)]⟩
                                          · exact ⟨(642400/804809:ℝ), (-484809/804809:ℝ), by norm_num, by
                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (1393/2048:ℝ) by linarith) (show (0:ℝ) ≤ (697/1024:ℝ) - a by linarith),
                                                mul_nonneg (show (0:ℝ) ≤ b - (-199/512:ℝ) by linarith) (show (0:ℝ) ≤ (-397/1024:ℝ) - b by linarith)]⟩
                                        · rcases le_or_gt a (1393/2048:ℝ) with h239 | h239
                                          · rcases le_or_gt b (-793/2048:ℝ) with h240 | h240
                                            · rcases le_or_gt a (2785/4096:ℝ) with h241 | h241
                                              · rcases le_or_gt b (-1587/4096:ℝ) with h242 | h242
                                                · rcases le_or_gt a (5569/8192:ℝ) with h243 | h243
                                                  · exact ⟨(21600/160729:ℝ), (159271/160729:ℝ), by norm_num, by
                                                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (87/128:ℝ) by linarith) (show (0:ℝ) ≤ (5569/8192:ℝ) - a by linarith),
                                                        mul_nonneg (show (0:ℝ) ≤ b - (-397/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-1587/4096:ℝ) - b by linarith)]⟩
                                                  · rcases le_or_gt b (-3175/8192:ℝ) with h244 | h244
                                                    · rcases le_or_gt a (11139/16384:ℝ) with h245 | h245
                                                      · exact ⟨(659375/4905073:ℝ), (4860552/4905073:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (5569/8192:ℝ) by linarith) (show (0:ℝ) ≤ (11139/16384:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-397/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-3175/8192:ℝ) - b by linarith)]⟩
                                                      · rcases le_or_gt b (-6351/16384:ℝ) with h246 | h246
                                                        · exact ⟨(645600/811249:ℝ), (-491249/811249:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11139/16384:ℝ) by linarith) (show (0:ℝ) ≤ (2785/4096:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-397/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-6351/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(84450000/627852721:ℝ), (622147279/627852721:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11139/16384:ℝ) by linarith) (show (0:ℝ) ≤ (2785/4096:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6351/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-3175/8192:ℝ) - b by linarith)]⟩
                                                    · exact ⟨(84450000/627852721:ℝ), (622147279/627852721:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5569/8192:ℝ) by linarith) (show (0:ℝ) ≤ (2785/4096:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-3175/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-1587/4096:ℝ) - b by linarith)]⟩
                                                · exact ⟨(845000/6278561:ℝ), (6221439/6278561:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (87/128:ℝ) by linarith) (show (0:ℝ) ≤ (2785/4096:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-1587/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-793/2048:ℝ) - b by linarith)]⟩
                                              · rcases le_or_gt b (-1587/4096:ℝ) with h247 | h247
                                                · rcases le_or_gt a (5571/8192:ℝ) with h248 | h248
                                                  · rcases le_or_gt b (-3175/8192:ℝ) with h249 | h249
                                                    · exact ⟨(161200/202409:ℝ), (-122409/202409:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (2785/4096:ℝ) by linarith) (show (0:ℝ) ≤ (5571/8192:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-397/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-3175/8192:ℝ) - b by linarith)]⟩
                                                    · rcases le_or_gt a (11141/16384:ℝ) with h250 | h250
                                                      · exact ⟨(845000/6278561:ℝ), (6221439/6278561:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (2785/4096:ℝ) by linarith) (show (0:ℝ) ≤ (11141/16384:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-3175/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-1587/4096:ℝ) - b by linarith)]⟩
                                                      · rcases le_or_gt b (-6349/16384:ℝ) with h251 | h251
                                                        · exact ⟨(25760/32321:ℝ), (-19521/32321:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11141/16384:ℝ) by linarith) (show (0:ℝ) ≤ (5571/8192:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-3175/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-6349/16384:ℝ) - b by linarith)]⟩
                                                        · exact ⟨(845000/6278561:ℝ), (6221439/6278561:ℝ), by norm_num, by
                                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11141/16384:ℝ) by linarith) (show (0:ℝ) ≤ (5571/8192:ℝ) - a by linarith),
                                                              mul_nonneg (show (0:ℝ) ≤ b - (-6349/16384:ℝ) by linarith) (show (0:ℝ) ≤ (-1587/4096:ℝ) - b by linarith)]⟩
                                                  · exact ⟨(642400/804809:ℝ), (-484809/804809:ℝ), by norm_num, by
                                                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (5571/8192:ℝ) by linarith) (show (0:ℝ) ≤ (1393/2048:ℝ) - a by linarith),
                                                        mul_nonneg (show (0:ℝ) ≤ b - (-397/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-1587/4096:ℝ) - b by linarith)]⟩
                                                · rcases le_or_gt a (5571/8192:ℝ) with h252 | h252
                                                  · exact ⟨(84550000/627859481:ℝ), (622140519/627859481:ℝ), by norm_num, by
                                                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (2785/4096:ℝ) by linarith) (show (0:ℝ) ≤ (5571/8192:ℝ) - a by linarith),
                                                        mul_nonneg (show (0:ℝ) ≤ b - (-1587/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-793/2048:ℝ) - b by linarith)]⟩
                                                  · rcases le_or_gt b (-3173/8192:ℝ) with h253 | h253
                                                    · rcases le_or_gt a (11143/16384:ℝ) with h254 | h254
                                                      · exact ⟨(84550000/627859481:ℝ), (622140519/627859481:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (5571/8192:ℝ) by linarith) (show (0:ℝ) ≤ (11143/16384:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-1587/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-3173/8192:ℝ) - b by linarith)]⟩
                                                      · exact ⟨(640800/801601:ℝ), (-481601/801601:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (11143/16384:ℝ) by linarith) (show (0:ℝ) ≤ (1393/2048:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-1587/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-3173/8192:ℝ) - b by linarith)]⟩
                                                    · exact ⟨(5287500/39241429:ℝ), (38883571/39241429:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5571/8192:ℝ) by linarith) (show (0:ℝ) ≤ (1393/2048:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-3173/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-793/2048:ℝ) - b by linarith)]⟩
                                            · exact ⟨(84650000/627866249:ℝ), (622133751/627866249:ℝ), by norm_num, by
                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (87/128:ℝ) by linarith) (show (0:ℝ) ≤ (1393/2048:ℝ) - a by linarith),
                                                  mul_nonneg (show (0:ℝ) ≤ b - (-793/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-99/256:ℝ) - b by linarith)]⟩
                                          · rcases le_or_gt b (-793/2048:ℝ) with h255 | h255
                                            · rcases le_or_gt a (2787/4096:ℝ) with h256 | h256
                                              · rcases le_or_gt b (-1587/4096:ℝ) with h257 | h257
                                                · exact ⟨(640800/801601:ℝ), (-481601/801601:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (1393/2048:ℝ) by linarith) (show (0:ℝ) ≤ (2787/4096:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-397/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-1587/4096:ℝ) - b by linarith)]⟩
                                                · rcases le_or_gt a (5573/8192:ℝ) with h258 | h258
                                                  · rcases le_or_gt b (-3173/8192:ℝ) with h259 | h259
                                                    · exact ⟨(4/5:ℝ), (-3/5:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (1393/2048:ℝ) by linarith) (show (0:ℝ) ≤ (5573/8192:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-1587/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-3173/8192:ℝ) - b by linarith)]⟩
                                                    · rcases le_or_gt a (11145/16384:ℝ) with h260 | h260
                                                      · exact ⟨(84650000/627866249:ℝ), (622133751/627866249:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (1393/2048:ℝ) by linarith) (show (0:ℝ) ≤ (11145/16384:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-3173/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-793/2048:ℝ) - b by linarith)]⟩
                                                      · exact ⟨(639200/798401:ℝ), (-478401/798401:ℝ), by norm_num, by
                                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (11145/16384:ℝ) by linarith) (show (0:ℝ) ≤ (5573/8192:ℝ) - a by linarith),
                                                            mul_nonneg (show (0:ℝ) ≤ b - (-3173/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-793/2048:ℝ) - b by linarith)]⟩
                                                  · exact ⟨(159600/199201:ℝ), (-119201/199201:ℝ), by norm_num, by
                                                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (5573/8192:ℝ) by linarith) (show (0:ℝ) ≤ (2787/4096:ℝ) - a by linarith),
                                                        mul_nonneg (show (0:ℝ) ≤ b - (-1587/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-793/2048:ℝ) - b by linarith)]⟩
                                              · exact ⟨(39800/49601:ℝ), (-29601/49601:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (2787/4096:ℝ) by linarith) (show (0:ℝ) ≤ (697/1024:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-397/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-793/2048:ℝ) - b by linarith)]⟩
                                            · rcases le_or_gt a (2787/4096:ℝ) with h261 | h261
                                              · rcases le_or_gt b (-1585/4096:ℝ) with h262 | h262
                                                · rcases le_or_gt a (5573/8192:ℝ) with h263 | h263
                                                  · exact ⟨(21175000/156967409:ℝ), (155532591/156967409:ℝ), by norm_num, by
                                                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (1393/2048:ℝ) by linarith) (show (0:ℝ) ≤ (5573/8192:ℝ) - a by linarith),
                                                        mul_nonneg (show (0:ℝ) ≤ b - (-793/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-1585/4096:ℝ) - b by linarith)]⟩
                                                  · rcases le_or_gt b (-3171/8192:ℝ) with h264 | h264
                                                    · exact ⟨(637600/795209:ℝ), (-475209/795209:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5573/8192:ℝ) by linarith) (show (0:ℝ) ≤ (2787/4096:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-793/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-3171/8192:ℝ) - b by linarith)]⟩
                                                    · exact ⟨(3390000/25114921:ℝ), (24885079/25114921:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5573/8192:ℝ) by linarith) (show (0:ℝ) ≤ (2787/4096:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-3171/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-1585/4096:ℝ) - b by linarith)]⟩
                                                · exact ⟨(1325000/9810569:ℝ), (9720681/9810569:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (1393/2048:ℝ) by linarith) (show (0:ℝ) ≤ (2787/4096:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-1585/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-99/256:ℝ) - b by linarith)]⟩
                                              · rcases le_or_gt b (-1585/4096:ℝ) with h265 | h265
                                                · exact ⟨(158800/197609:ℝ), (-117609/197609:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (2787/4096:ℝ) by linarith) (show (0:ℝ) ≤ (697/1024:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-793/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-1585/4096:ℝ) - b by linarith)]⟩
                                                · rcases le_or_gt a (5575/8192:ℝ) with h266 | h266
                                                  · exact ⟨(84850000/627879809:ℝ), (622120191/627879809:ℝ), by norm_num, by
                                                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (2787/4096:ℝ) by linarith) (show (0:ℝ) ≤ (5575/8192:ℝ) - a by linarith),
                                                        mul_nonneg (show (0:ℝ) ≤ b - (-1585/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-99/256:ℝ) - b by linarith)]⟩
                                                  · rcases le_or_gt b (-3169/8192:ℝ) with h267 | h267
                                                    · exact ⟨(632800/785681:ℝ), (-465681/785681:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5575/8192:ℝ) by linarith) (show (0:ℝ) ≤ (697/1024:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-1585/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-3169/8192:ℝ) - b by linarith)]⟩
                                                    · exact ⟨(21225000/156970801:ℝ), (155529199/156970801:ℝ), by norm_num, by
                                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (5575/8192:ℝ) by linarith) (show (0:ℝ) ≤ (697/1024:ℝ) - a by linarith),
                                                          mul_nonneg (show (0:ℝ) ≤ b - (-3169/8192:ℝ) by linarith) (show (0:ℝ) ≤ (-99/256:ℝ) - b by linarith)]⟩
                                      · exact ⟨(39400/48809:ℝ), (-28809/48809:ℝ), by norm_num, by
                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (697/1024:ℝ) by linarith) (show (0:ℝ) ≤ (349/512:ℝ) - a by linarith),
                                            mul_nonneg (show (0:ℝ) ≤ b - (-199/512:ℝ) by linarith) (show (0:ℝ) ≤ (-99/256:ℝ) - b by linarith)]⟩
                                  · exact ⟨(992/1217:ℝ), (-705/1217:ℝ), by norm_num, by
                                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (349/512:ℝ) by linarith) (show (0:ℝ) ≤ (175/256:ℝ) - a by linarith),
                                        mul_nonneg (show (0:ℝ) ≤ b - (-25/64:ℝ) by linarith) (show (0:ℝ) ≤ (-99/256:ℝ) - b by linarith)]⟩
                                · rcases le_or_gt a (349/512:ℝ) with h268 | h268
                                  · rcases le_or_gt b (-197/512:ℝ) with h269 | h269
                                    · rcases le_or_gt a (697/1024:ℝ) with h270 | h270
                                      · exact ⟨(84950000/627886601:ℝ), (622113399/627886601:ℝ), by norm_num, by
                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (87/128:ℝ) by linarith) (show (0:ℝ) ≤ (697/1024:ℝ) - a by linarith),
                                            mul_nonneg (show (0:ℝ) ≤ b - (-99/256:ℝ) by linarith) (show (0:ℝ) ≤ (-197/512:ℝ) - b by linarith)]⟩
                                      · rcases le_or_gt b (-395/1024:ℝ) with h271 | h271
                                        · rcases le_or_gt a (1395/2048:ℝ) with h272 | h272
                                          · rcases le_or_gt b (-791/2048:ℝ) with h273 | h273
                                            · rcases le_or_gt a (2789/4096:ℝ) with h274 | h274
                                              · rcases le_or_gt b (-1583/4096:ℝ) with h275 | h275
                                                · rcases le_or_gt a (5577/8192:ℝ) with h276 | h276
                                                  · exact ⟨(8500/62789:ℝ), (62211/62789:ℝ), by norm_num, by
                                                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (697/1024:ℝ) by linarith) (show (0:ℝ) ≤ (5577/8192:ℝ) - a by linarith),
                                                        mul_nonneg (show (0:ℝ) ≤ b - (-99/256:ℝ) by linarith) (show (0:ℝ) ≤ (-1583/4096:ℝ) - b by linarith)]⟩
                                                  · exact ⟨(25120/31049:ℝ), (-18249/31049:ℝ), by norm_num, by
                                                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (5577/8192:ℝ) by linarith) (show (0:ℝ) ≤ (2789/4096:ℝ) - a by linarith),
                                                        mul_nonneg (show (0:ℝ) ≤ b - (-99/256:ℝ) by linarith) (show (0:ℝ) ≤ (-1583/4096:ℝ) - b by linarith)]⟩
                                                · exact ⟨(21275000/156974201:ℝ), (155525799/156974201:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (697/1024:ℝ) by linarith) (show (0:ℝ) ≤ (2789/4096:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-1583/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-791/2048:ℝ) - b by linarith)]⟩
                                              · exact ⟨(624800/769961:ℝ), (-449961/769961:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (2789/4096:ℝ) by linarith) (show (0:ℝ) ≤ (1395/2048:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-99/256:ℝ) by linarith) (show (0:ℝ) ≤ (-791/2048:ℝ) - b by linarith)]⟩
                                            · exact ⟨(3410000/25116281:ℝ), (24883719/25116281:ℝ), by norm_num, by
                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (697/1024:ℝ) by linarith) (show (0:ℝ) ≤ (1395/2048:ℝ) - a by linarith),
                                                  mul_nonneg (show (0:ℝ) ≤ b - (-791/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-395/1024:ℝ) - b by linarith)]⟩
                                          · rcases le_or_gt b (-791/2048:ℝ) with h277 | h277
                                            · exact ⟨(155600/191321:ℝ), (-111321/191321:ℝ), by norm_num, by
                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (1395/2048:ℝ) by linarith) (show (0:ℝ) ≤ (349/512:ℝ) - a by linarith),
                                                  mul_nonneg (show (0:ℝ) ≤ b - (-99/256:ℝ) by linarith) (show (0:ℝ) ≤ (-791/2048:ℝ) - b by linarith)]⟩
                                            · rcases le_or_gt a (2791/4096:ℝ) with h278 | h278
                                              · rcases le_or_gt b (-1581/4096:ℝ) with h279 | h279
                                                · exact ⟨(9700/11909:ℝ), (-6909/11909:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (1395/2048:ℝ) by linarith) (show (0:ℝ) ≤ (2791/4096:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-791/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-1581/4096:ℝ) - b by linarith)]⟩
                                                · exact ⟨(5337500/39244829:ℝ), (38880171/39244829:ℝ), by norm_num, by
                                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (1395/2048:ℝ) by linarith) (show (0:ℝ) ≤ (2791/4096:ℝ) - a by linarith),
                                                      mul_nonneg (show (0:ℝ) ≤ b - (-1581/4096:ℝ) by linarith) (show (0:ℝ) ≤ (-395/1024:ℝ) - b by linarith)]⟩
                                              · exact ⟨(616800/754441:ℝ), (-434441/754441:ℝ), by norm_num, by
                                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (2791/4096:ℝ) by linarith) (show (0:ℝ) ≤ (349/512:ℝ) - a by linarith),
                                                    mul_nonneg (show (0:ℝ) ≤ b - (-791/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-395/1024:ℝ) - b by linarith)]⟩
                                        · exact ⟨(85550000/627927521:ℝ), (622072479/627927521:ℝ), by norm_num, by
                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (697/1024:ℝ) by linarith) (show (0:ℝ) ≤ (349/512:ℝ) - a by linarith),
                                              mul_nonneg (show (0:ℝ) ≤ b - (-395/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-197/512:ℝ) - b by linarith)]⟩
                                    · exact ⟨(85850000/627948089:ℝ), (622051911/627948089:ℝ), by norm_num, by
                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (87/128:ℝ) by linarith) (show (0:ℝ) ≤ (349/512:ℝ) - a by linarith),
                                          mul_nonneg (show (0:ℝ) ≤ b - (-197/512:ℝ) by linarith) (show (0:ℝ) ≤ (-49/128:ℝ) - b by linarith)]⟩
                                  · rcases le_or_gt b (-197/512:ℝ) with h280 | h280
                                    · rcases le_or_gt a (699/1024:ℝ) with h281 | h281
                                      · rcases le_or_gt b (-395/1024:ℝ) with h282 | h282
                                        · exact ⟨(2400/2929:ℝ), (-1679/2929:ℝ), by norm_num, by
                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (349/512:ℝ) by linarith) (show (0:ℝ) ≤ (699/1024:ℝ) - a by linarith),
                                              mul_nonneg (show (0:ℝ) ≤ b - (-99/256:ℝ) by linarith) (show (0:ℝ) ≤ (-395/1024:ℝ) - b by linarith)]⟩
                                        · rcases le_or_gt a (1397/2048:ℝ) with h283 | h283
                                          · rcases le_or_gt b (-789/2048:ℝ) with h284 | h284
                                            · exact ⟨(38200/46481:ℝ), (-26481/46481:ℝ), by norm_num, by
                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (349/512:ℝ) by linarith) (show (0:ℝ) ≤ (1397/2048:ℝ) - a by linarith),
                                                  mul_nonneg (show (0:ℝ) ≤ b - (-395/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-789/2048:ℝ) - b by linarith)]⟩
                                            · exact ⟨(85850000/627948089:ℝ), (622051911/627948089:ℝ), by norm_num, by
                                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (349/512:ℝ) by linarith) (show (0:ℝ) ≤ (1397/2048:ℝ) - a by linarith),
                                                  mul_nonneg (show (0:ℝ) ≤ b - (-789/2048:ℝ) by linarith) (show (0:ℝ) ≤ (-197/512:ℝ) - b by linarith)]⟩
                                          · exact ⟨(24160/29201:ℝ), (-16401/29201:ℝ), by norm_num, by
                                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (1397/2048:ℝ) by linarith) (show (0:ℝ) ≤ (699/1024:ℝ) - a by linarith),
                                                mul_nonneg (show (0:ℝ) ≤ b - (-395/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-197/512:ℝ) - b by linarith)]⟩
                                      · exact ⟨(240/289:ℝ), (-161/289:ℝ), by norm_num, by
                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (699/1024:ℝ) by linarith) (show (0:ℝ) ≤ (175/256:ℝ) - a by linarith),
                                            mul_nonneg (show (0:ℝ) ≤ b - (-99/256:ℝ) by linarith) (show (0:ℝ) ≤ (-197/512:ℝ) - b by linarith)]⟩
                                    · rcases le_or_gt a (699/1024:ℝ) with h285 | h285
                                      · exact ⟨(86150000/627968729:ℝ), (622031271/627968729:ℝ), by norm_num, by
                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (349/512:ℝ) by linarith) (show (0:ℝ) ≤ (699/1024:ℝ) - a by linarith),
                                            mul_nonneg (show (0:ℝ) ≤ b - (-197/512:ℝ) by linarith) (show (0:ℝ) ≤ (-49/128:ℝ) - b by linarith)]⟩
                                      · rcases le_or_gt b (-393/1024:ℝ) with h286 | h286
                                        · exact ⟨(9300/11149:ℝ), (-6149/11149:ℝ), by norm_num, by
                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (699/1024:ℝ) by linarith) (show (0:ℝ) ≤ (175/256:ℝ) - a by linarith),
                                              mul_nonneg (show (0:ℝ) ≤ b - (-197/512:ℝ) by linarith) (show (0:ℝ) ≤ (-393/1024:ℝ) - b by linarith)]⟩
                                        · exact ⟨(3470000/25120409:ℝ), (24879591/25120409:ℝ), by norm_num, by
                                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (699/1024:ℝ) by linarith) (show (0:ℝ) ≤ (175/256:ℝ) - a by linarith),
                                              mul_nonneg (show (0:ℝ) ≤ b - (-393/1024:ℝ) by linarith) (show (0:ℝ) ≤ (-49/128:ℝ) - b by linarith)]⟩
                              · exact ⟨(584800/694361:ℝ), (-374361/694361:ℝ), by norm_num, by
                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (175/256:ℝ) by linarith) (show (0:ℝ) ≤ (11/16:ℝ) - a by linarith),
                                    mul_nonneg (show (0:ℝ) ≤ b - (-25/64:ℝ) by linarith) (show (0:ℝ) ≤ (-49/128:ℝ) - b by linarith)]⟩
                            · rcases le_or_gt a (175/256:ℝ) with h287 | h287
                              · exact ⟨(87050000/628031081:ℝ), (621968919/628031081:ℝ), by norm_num, by
                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (87/128:ℝ) by linarith) (show (0:ℝ) ≤ (175/256:ℝ) - a by linarith),
                                    mul_nonneg (show (0:ℝ) ≤ b - (-49/128:ℝ) by linarith) (show (0:ℝ) ≤ (-3/8:ℝ) - b by linarith)]⟩
                              · rcases le_or_gt b (-97/256:ℝ) with h288 | h288
                                · rcases le_or_gt a (351/512:ℝ) with h289 | h289
                                  · rcases le_or_gt b (-195/512:ℝ) with h290 | h290
                                    · rcases le_or_gt a (701/1024:ℝ) with h291 | h291
                                      · exact ⟨(87350000/628052009:ℝ), (621947991/628052009:ℝ), by norm_num, by
                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (175/256:ℝ) by linarith) (show (0:ℝ) ≤ (701/1024:ℝ) - a by linarith),
                                            mul_nonneg (show (0:ℝ) ≤ b - (-49/128:ℝ) by linarith) (show (0:ℝ) ≤ (-195/512:ℝ) - b by linarith)]⟩
                                      · exact ⟨(22880/26849:ℝ), (-14049/26849:ℝ), by norm_num, by
                                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (701/1024:ℝ) by linarith) (show (0:ℝ) ≤ (351/512:ℝ) - a by linarith),
                                            mul_nonneg (show (0:ℝ) ≤ b - (-49/128:ℝ) by linarith) (show (0:ℝ) ≤ (-195/512:ℝ) - b by linarith)]⟩
                                    · exact ⟨(3530000/25124609:ℝ), (24875391/25124609:ℝ), by norm_num, by
                                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (175/256:ℝ) by linarith) (show (0:ℝ) ≤ (351/512:ℝ) - a by linarith),
                                          mul_nonneg (show (0:ℝ) ≤ b - (-195/512:ℝ) by linarith) (show (0:ℝ) ≤ (-97/256:ℝ) - b by linarith)]⟩
                                  · exact ⟨(560800/651401:ℝ), (-331401/651401:ℝ), by norm_num, by
                                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (351/512:ℝ) by linarith) (show (0:ℝ) ≤ (11/16:ℝ) - a by linarith),
                                        mul_nonneg (show (0:ℝ) ≤ b - (-49/128:ℝ) by linarith) (show (0:ℝ) ≤ (-97/256:ℝ) - b by linarith)]⟩
                                · exact ⟨(895000/6282041:ℝ), (6217959/6282041:ℝ), by norm_num, by
                                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (175/256:ℝ) by linarith) (show (0:ℝ) ≤ (11/16:ℝ) - a by linarith),
                                      mul_nonneg (show (0:ℝ) ≤ b - (-97/256:ℝ) by linarith) (show (0:ℝ) ≤ (-3/8:ℝ) - b by linarith)]⟩
              · exact ⟨(560800/651401:ℝ), (-331401/651401:ℝ), by norm_num, by
                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (11/16:ℝ) by linarith) (show (0:ℝ) ≤ (3/4:ℝ) - a by linarith),
                    mul_nonneg (show (0:ℝ) ≤ b - (-1/2:ℝ) by linarith) (show (0:ℝ) ≤ (-3/8:ℝ) - b by linarith)]⟩
            · rcases le_or_gt a (11/16:ℝ) with h292 | h292
              · exact ⟨(22675000/157072649:ℝ), (155427351/157072649:ℝ), by norm_num, by
                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (5/8:ℝ) by linarith) (show (0:ℝ) ≤ (11/16:ℝ) - a by linarith),
                    mul_nonneg (show (0:ℝ) ≤ b - (-3/8:ℝ) by linarith) (show (0:ℝ) ≤ (-1/4:ℝ) - b by linarith)]⟩
              · rcases le_or_gt b (-5/16:ℝ) with h293 | h293
                · rcases le_or_gt a (23/32:ℝ) with h294 | h294
                  · rcases le_or_gt b (-11/32:ℝ) with h295 | h295
                    · rcases le_or_gt a (45/64:ℝ) with h296 | h296
                      · rcases le_or_gt b (-23/64:ℝ) with h297 | h297
                        · rcases le_or_gt a (89/128:ℝ) with h298 | h298
                          · rcases le_or_gt b (-47/128:ℝ) with h299 | h299
                            · rcases le_or_gt a (177/256:ℝ) with h300 | h300
                              · exact ⟨(91950000/628381921:ℝ), (621618079/628381921:ℝ), by norm_num, by
                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (11/16:ℝ) by linarith) (show (0:ℝ) ≤ (177/256:ℝ) - a by linarith),
                                    mul_nonneg (show (0:ℝ) ≤ b - (-3/8:ℝ) by linarith) (show (0:ℝ) ≤ (-47/128:ℝ) - b by linarith)]⟩
                              · exact ⟨(8100/9061:ℝ), (-4061/9061:ℝ), by norm_num, by
                                  linarith [mul_nonneg (show (0:ℝ) ≤ a - (177/256:ℝ) by linarith) (show (0:ℝ) ≤ (89/128:ℝ) - a by linarith),
                                    mul_nonneg (show (0:ℝ) ≤ b - (-3/8:ℝ) by linarith) (show (0:ℝ) ≤ (-47/128:ℝ) - b by linarith)]⟩
                            · exact ⟨(24800/160961:ℝ), (159039/160961:ℝ), by norm_num, by
                                linarith [mul_nonneg (show (0:ℝ) ≤ a - (11/16:ℝ) by linarith) (show (0:ℝ) ≤ (89/128:ℝ) - a by linarith),
                                  mul_nonneg (show (0:ℝ) ≤ b - (-47/128:ℝ) by linarith) (show (0:ℝ) ≤ (-23/64:ℝ) - b by linarith)]⟩
                          · exact ⟨(975/1073:ℝ), (-448/1073:ℝ), by norm_num, by
                              linarith [mul_nonneg (show (0:ℝ) ≤ a - (89/128:ℝ) by linarith) (show (0:ℝ) ≤ (45/64:ℝ) - a by linarith),
                                mul_nonneg (show (0:ℝ) ≤ b - (-3/8:ℝ) by linarith) (show (0:ℝ) ≤ (-23/64:ℝ) - b by linarith)]⟩
                        · exact ⟨(100/629:ℝ), (621/629:ℝ), by norm_num, by
                            linarith [mul_nonneg (show (0:ℝ) ≤ a - (11/16:ℝ) by linarith) (show (0:ℝ) ≤ (45/64:ℝ) - a by linarith),
                              mul_nonneg (show (0:ℝ) ≤ b - (-23/64:ℝ) by linarith) (show (0:ℝ) ≤ (-11/32:ℝ) - b by linarith)]⟩
                      · exact ⟨(30200/32801:ℝ), (-12801/32801:ℝ), by norm_num, by
                          linarith [mul_nonneg (show (0:ℝ) ≤ a - (45/64:ℝ) by linarith) (show (0:ℝ) ≤ (23/32:ℝ) - a by linarith),
                            mul_nonneg (show (0:ℝ) ≤ b - (-3/8:ℝ) by linarith) (show (0:ℝ) ≤ (-11/32:ℝ) - b by linarith)]⟩
                    · exact ⟨(1120/6449:ℝ), (6351/6449:ℝ), by norm_num, by
                        linarith [mul_nonneg (show (0:ℝ) ≤ a - (11/16:ℝ) by linarith) (show (0:ℝ) ≤ (23/32:ℝ) - a by linarith),
                          mul_nonneg (show (0:ℝ) ≤ b - (-11/32:ℝ) by linarith) (show (0:ℝ) ≤ (-5/16:ℝ) - b by linarith)]⟩
                  · exact ⟨(4720/5081:ℝ), (-1881/5081:ℝ), by norm_num, by
                      linarith [mul_nonneg (show (0:ℝ) ≤ a - (23/32:ℝ) by linarith) (show (0:ℝ) ≤ (3/4:ℝ) - a by linarith),
                        mul_nonneg (show (0:ℝ) ≤ b - (-3/8:ℝ) by linarith) (show (0:ℝ) ≤ (-5/16:ℝ) - b by linarith)]⟩
                · exact ⟨(8400/40441:ℝ), (39559/40441:ℝ), by norm_num, by
                    linarith [mul_nonneg (show (0:ℝ) ≤ a - (11/16:ℝ) by linarith) (show (0:ℝ) ≤ (3/4:ℝ) - a by linarith),
                      mul_nonneg (show (0:ℝ) ≤ b - (-5/16:ℝ) by linarith) (show (0:ℝ) ≤ (-1/4:ℝ) - b by linarith)]⟩
        · exact ⟨(39200/162401:ℝ), (157599/162401:ℝ), by norm_num, by
            linarith [mul_nonneg (show (0:ℝ) ≤ a - (1/2:ℝ) by linarith) (show (0:ℝ) ≤ (3/4:ℝ) - a by linarith),
              mul_nonneg (show (0:ℝ) ≤ b - (-1/4:ℝ) by linarith) (show (0:ℝ) ≤ (0:ℝ) - b by linarith)]⟩
      · rcases le_or_gt b (-1/4:ℝ) with h301 | h301
        · exact ⟨(495200/543161:ℝ), (-223161/543161:ℝ), by norm_num, by
            linarith [mul_nonneg (show (0:ℝ) ≤ a - (3/4:ℝ) by linarith) (show (0:ℝ) ≤ (1:ℝ) - a by linarith),
              mul_nonneg (show (0:ℝ) ≤ b - (-1/2:ℝ) by linarith) (show (0:ℝ) ≤ (-1/4:ℝ) - b by linarith)]⟩
        · exact ⟨(90800/91529:ℝ), (-11529/91529:ℝ), by norm_num, by
            linarith [mul_nonneg (show (0:ℝ) ≤ a - (3/4:ℝ) by linarith) (show (0:ℝ) ≤ (1:ℝ) - a by linarith),
              mul_nonneg (show (0:ℝ) ≤ b - (-1/4:ℝ) by linarith) (show (0:ℝ) ≤ (0:ℝ) - b by linarith)]⟩
    · exact ⟨(360/481:ℝ), (319/481:ℝ), by norm_num, by
        linarith [mul_nonneg (show (0:ℝ) ≤ a - (1/2:ℝ) by linarith) (show (0:ℝ) ≤ (1:ℝ) - a by linarith),
          mul_nonneg (show (0:ℝ) ≤ b - (0:ℝ) by linarith) (show (0:ℝ) ≤ (1/2:ℝ) - b by linarith)]⟩

/-- Couverture des deux lobes pour tout `ρ ≥ 0,7577`. Le lobe gauche s'obtient par la
symétrie centrale `(a, b) ↦ (-a, -b)`, qui correspond à `u ↦ -u`. -/
theorem couverture (ρ a b : ℝ) (hρ : 7577 / 10000 ≤ ρ) (hb : b ^ 2 ≤ a ^ 2 * (1 - a ^ 2)) :
    ∃ s c : ℝ, s ^ 2 + c ^ 2 = 1 ∧ (a - s) ^ 2 + (b - s * c) ^ 2 ≤ (ρ * (1 + c) / 2) ^ 2 := by
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
  have hb2 : b ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (a ^ 2 - 1 / 2)]
  have ha1 : a ≤ 1 := by nlinarith
  have ha0 : -1 ≤ a := by nlinarith
  have hb1 : b ≤ 1 / 2 := by nlinarith
  have hb0 : -1 / 2 ≤ b := by nlinarith
  have h0 : ∃ s c : ℝ, s ^ 2 + c ^ 2 = 1 ∧
      (a - s) ^ 2 + (b - s * c) ^ 2 ≤ (7577 / 10000 * (1 + c) / 2) ^ 2 := by
    rcases le_total 0 a with ha | ha
    · exact couverture_droite a b ha ha1 hb0 hb1
    · obtain ⟨s, c, hsc, hd⟩ := couverture_droite (-a) (-b) (by linarith) (by linarith)
        (by linarith) (by linarith)
      exact ⟨-s, c, by rw [neg_sq]; exact hsc, by linarith⟩
  obtain ⟨s, c, hsc, hd⟩ := h0
  have hc : -1 ≤ c := by nlinarith [sq_nonneg s]
  have h1 : 0 ≤ 7577 / 10000 * (1 + c) / 2 := by linarith
  have h2 : 7577 / 10000 * (1 + c) / 2 ≤ ρ * (1 + c) / 2 := by
    have := mul_le_mul_of_nonneg_right hρ (show (0 : ℝ) ≤ 1 + c by linarith)
    linarith
  have := mul_self_le_mul_self h1 h2
  exact ⟨s, c, hsc, by linarith⟩

/-- **Seuil de phase nulle.** Pour `ρ ≥ 0,7577`, les disques recouvrent les deux lobes.
Pour `0 ≤ ρ ≤ 0,7576`, un point du lobe droit reste libre. Le seuil `ρ₀` de la note est
donc compris entre `0,7576` et `0,7577`. -/
theorem seuil_phase0 :
    (∀ ρ : ℝ, 7577 / 10000 ≤ ρ → ∀ a b : ℝ, b ^ 2 ≤ a ^ 2 * (1 - a ^ 2) →
      ∃ s c : ℝ, s ^ 2 + c ^ 2 = 1 ∧ (a - s) ^ 2 + (b - s * c) ^ 2 ≤ (ρ * (1 + c) / 2) ^ 2) ∧
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 7576 / 10000 → ∃ a b : ℝ, b ^ 2 ≤ a ^ 2 * (1 - a ^ 2) ∧
      ∀ s c : ℝ, s ^ 2 + c ^ 2 = 1 → (ρ * (1 + c) / 2) ^ 2 < (a - s) ^ 2 + (b - s * c) ^ 2) :=
  ⟨fun ρ hρ a b hb => couverture ρ a b hρ hb,
    fun ρ hρ0 hρ => ⟨678875 / 1000000, -388749 / 1000000, by norm_num,
      fun s c hsc => point_libre ρ s c hρ0 hρ hsc⟩⟩

end ObreyPhase0
