# obrey-lean

[![Lean Action CI](https://github.com/taubret/obrey-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/taubret/obrey-lean/actions/workflows/lean_action_ci.yml)

Formalisation en **Lean 4** et **Mathlib** d'un résultat géométrique du dossier Obrey
([Zenodo, DOI 10.5281/zenodo.24851886](https://doi.org/10.5281/zenodo.24851886)).

## Le théorème

Dans l'espace euclidien de dimension 3, soit `γ : [a, b] → ℝ³` une courbe continue telle que :

- `γ(a) = 0` : la courbe part de l'origine ;
- `‖γ(b)‖ = R` : elle atteint la distance `R` ;
- `‖γ(u)‖ ≤ R` pour tout `u` : elle ne la dépasse jamais.

Alors la réunion des images de la courbe par **toutes les isométries linéaires** de l'espace
est **exactement la boule fermée de rayon `R`**.

La courbe en huit `u ↦ R (sin u, sin u cos u, 0)` du dossier Obrey en est un cas particulier.

Énoncé Lean : `union_copies_boule`, dans [`Obrey/Boule.lean`](Obrey/Boule.lean).

### Version rotations (SO(3))

Le même résultat reste vrai avec les seules **rotations**, c'est-à-dire les isométries
linéaires de déterminant 1. Il n'y a besoin d'aucun miroir.
Énoncé Lean : `ObreyRotations.union_rotations_boule`, dans [`Obrey/Rotations.lean`](Obrey/Rotations.lean).

Idée : une réflexion envoie `γ(u)` sur `p` mais a pour déterminant -1. On la compose avec
une seconde réflexion par rapport à un plan contenant `p`, qui laisse `p` en place.
Le produit a pour déterminant (-1) × (-1) = 1.

### Seuil exact 11/27 à rayon constant

Dans [`Obrey/Seuil.lean`](Obrey/Seuil.lean), avec `A = 1` :

- `identite_seuil` : l'identité polynomiale de la note « Seuils et démonstrations » (éq. 12) ;
- `disque_dans_lobe` : le bord du lobe droit reste à distance au moins 11/27 du point (16/27, 0) ;
- `contacts` : cette distance vaut exactement 11/27 en x = 1 et x = 1/3 ;
- `aucun_disque_plus_grand` : aucun disque centré sur l'axe ne peut avoir un rayon plus grand ;
- `seuil_onze_vingt_septiemes` : **théorème complet**. Les disques de rayon constant `R`
  centrés sur le huit `y² = x²(1 - x²)` recouvrent les deux lobes `b² ≤ a²(1 - a²)`
  si et seulement si `R ≥ 11/27`.

La preuve de couverture n'utilise pas l'argument de convexité de la note. Elle montre
directement que, pour tout point d'un lobe, l'un de quatre points du huit est à distance
au plus 11/27 : le point du bord à la verticale, le croisement, la pointe ou le point de
contact (1/3, 2√2/9).

### Boule pulsante à phase 90° : seuil ρ = 2

Dans [`Obrey/Phase90.lean`](Obrey/Phase90.lean) : à phase 90°, le rayon vaut `ρ (1 - x)/2`
au point `(x, y)` du huit. Le théorème `ObreyPhase90.seuil_phase90` montre que les disques
recouvrent les deux lobes **si et seulement si ρ ≥ 2**. Pour ρ < 2, le point `(1 - (2 - ρ)/16, 0)`
du lobe droit reste libre. 
Dans [`Obrey/LobeGauche.lean`](Obrey/LobeGauche.lean), `ObreyLobeGauche.seuil_lobe_gauche` :
il existe une racine r∗ de `P(r) = r⁵ + 2r⁴ + 180r³ - 792r² + 1040r - 352` dans (0,519 ; 0,520)
telle que, pour ρ < r∗, le point `(r∗ - 1, 0)` du lobe gauche reste libre. Le certificat
d'élimination de la note (relations de contact ⇒ P(r) = 0) est vérifié.
Le théorème complet `ObreyLobeGauche.seuil_lobe_gauche_complet` montre que le lobe gauche
est comblé **si et seulement si ρ ≥ r∗**.

### Boule pulsante à phase nulle : 0,7576 < ρ₀ ≤ 0,7577

Dans [`Obrey/Phase0.lean`](Obrey/Phase0.lean), `ObreyPhase0.seuil_phase0` : à phase nulle
(rayon `ρ (1 + cos u)/2`), les deux lobes sont comblés pour ρ ≥ 0,7577, et un point du lobe
droit reste libre pour ρ ≤ 0,7576. La note estimait ρ₀ ≃ 0,757666 sans certifier que c'était
le seuil global ; l'encadrement est maintenant démontré.

- Point libre : certificat de positivité par somme de carrés, à coefficients rationnels exacts.
- Couverture : 302 cases rectangulaires, chacune contenue dans un disque centré en un point
  rationnel du huit.

## Idée de la preuve

1. Une isométrie conserve la norme : chaque copie de la courbe reste dans la boule.
2. Pour un point `p` de la boule, la fonction `u ↦ ‖γ(u)‖` est continue et va de `0` à `R`.
   Le théorème des valeurs intermédiaires donne un `u` tel que `‖γ(u)‖ = ‖p‖`.
3. La réflexion par rapport au plan médiateur de `γ(u)` et `p` envoie l'un sur l'autre.

## Vérifier la preuve

La preuve est revérifiée automatiquement par GitHub à chaque mise à jour (badge ci-dessus).
Pour la vérifier sur votre machine, avec [Lean 4](https://lean-lang.org) installé :

```
git clone https://github.com/taubret/obrey-lean.git
cd obrey-lean
lake exe cache get
lake build
```

La commande se termine par `Build completed successfully`.

## Limites

- Le seuil 11/27 est démontré pour la section plane centrale. Le passage au volume en 3D
  (rétraction de la note) n'est pas formalisé.
- Le résultat est un théorème de géométrie. Il ne dit rien de l'interprétation physique
  du dossier Obrey.

## Auteur

Titouan Aubret. Formalisation réalisée avec l'assistance de Claude (Anthropic) ;
la preuve est entièrement vérifiée par Lean.
