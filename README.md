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

- La preuve utilise toutes les isométries linéaires, donc aussi les réflexions.
  La version restreinte aux rotations (groupe SO(3)) reste à formaliser.
- Le résultat est un théorème de géométrie. Il ne dit rien de l'interprétation physique
  du dossier Obrey.

## Auteur

Titouan Aubret. Formalisation réalisée avec l'assistance de Claude (Anthropic) ;
la preuve est entièrement vérifiée par Lean.
