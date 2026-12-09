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
- `aucun_disque_plus_grand` : aucun disque centré sur l'axe ne peut avoir un rayon plus grand.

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

- Seuil 11/27 : le passage d'un disque quelconque à un disque centré sur l'axe
  (argument de convexité et de symétrie) et le lien avec la réunion des boules
  ne sont pas encore formalisés.
- Le résultat est un théorème de géométrie. Il ne dit rien de l'interprétation physique
  du dossier Obrey.

## Auteur

Titouan Aubret. Formalisation réalisée avec l'assistance de Claude (Anthropic) ;
la preuve est entièrement vérifiée par Lean.
