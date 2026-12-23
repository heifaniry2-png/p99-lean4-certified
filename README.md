# P-99 en Lean 4 : problèmes P01 à P20 certifiés

Ce dépôt contient des solutions **prouvées en Lean 4** des vingt premiers problèmes
des *99 problèmes Prolog* (P-99) de Werner Hett.

Pour chaque problème :

- le programme Prolog est traduit en une **définition par règles** (`inductive … : Prop`) :
  chaque clause Prolog devient une règle ;
- un **exemple** de l'énoncé est prouvé ;
- des **théorèmes** sont prouvés pour toutes les listes : correction, existence et unicité
  du résultat, et d'autres propriétés selon le problème.

Les fichiers ne contiennent **aucun code exécutable** : seulement des affirmations (`Prop`),
des théorèmes et leurs preuves. Lean ne calcule rien, il vérifie les raisonnements.

## Contenu

| Dossier / fichier | Contenu |
|---|---|
| `lean/P01.lean` … `lean/P20.lean` | un fichier indépendant par problème |
| `P01-P20.lean` | les vingt problèmes dans un seul fichier |

Chaque fichier de `lean/` se vérifie seul. Quand un problème utilise une définition d'un
problème précédent (par exemple P06 utilise l'inverse de P05), cette définition est recopiée
au début du fichier, sous la mention « Repris de … ».

## Les problèmes

| Problème | Énoncé | Ce qui est prouvé |
|---|---|---|
| P01 | dernier élément | liste vide exclue, appartenance, unicité, existence, lien avec `++` |
| P02 | avant-dernier élément | listes trop courtes exclues, appartenance, unicité, existence, lien avec `++` |
| P03 | K-ième élément | pas de numéro 0, bornes, appartenance, unicité, existence, lien avec `++` |
| P04 | nombre d'éléments | correction, existence, unicité, équivalence avec `List.length`, concaténation |
| P05 | inverser une liste | correction, existence, unicité, équivalence avec `List.reverse`, longueur, symétrie |
| P06 | palindrome | palindrome ⇔ `l.reverse = l`, cas simples, encadrement par un élément |
| P07 | aplatir une liste imbriquée | existence, unicité |
| P08 | supprimer les doublons consécutifs | aucun doublon consécutif dans le résultat, existence, unicité |
| P09 | regrouper les doublons consécutifs | recoller les groupes redonne la liste, existence, unicité |
| P10 | codage par plages | existence, unicité (à partir de P09) |
| P11 | codage par plages modifié | existence, unicité |
| P12 | décodage | existence, unicité |
| P13 | codage direct | décoder le code redonne la liste, unicité |
| P14 | dupliquer chaque élément | existence, unicité, longueur doublée |
| P15 | répéter chaque élément n fois | existence, unicité, longueur multipliée par n |
| P16 | supprimer un élément sur n | le résultat est une sous-liste, existence, unicité |
| P17 | couper une liste en deux | `l = l₁ ++ l₂` avec la bonne longueur, existence, unicité |
| P18 | extraire une tranche | longueur et position de la tranche, existence, unicité |
| P19 | rotation vers la gauche | même longueur, mêmes éléments, existence, unicité |
| P20 | retirer le K-ième élément | lien avec P03, `l = a ++ x :: b` et `r = a ++ b`, existence, unicité |

Remarques :

- P19 traite les rotations vers la gauche (n ≥ 0). Une rotation de −k correspond à une
  rotation de « longueur − k ».
- P07 et P11 utilisent deux types de données (liste imbriquée, élément codé). Ce ne sont
  pas des programmes.
- Pour P08 à P13, l'existence est prouvée pour des éléments comparables (`DecidableEq`).

## Vérifier les preuves

Le plus simple, sans rien installer :

1. Ouvrir l'éditeur en ligne **https://live.lean-lang.org/** (version « Latest Mathlib »).
2. Copier-coller le contenu d'un fichier `.lean`.
3. Le panneau de droite doit afficher « No messages » dans « All Messages ».

Les fichiers ont été vérifiés avec **Lean v4.38.0-rc2**, sans erreur et sans `sorry`.
Ils n'utilisent que le cœur de Lean, sans Mathlib.

Les preuves s'appuient au plus sur les trois axiomes standards de Lean (`propext`,
`Classical.choice`, `Quot.sound`), ajoutés par les tactiques `simp` et `omega`.
Beaucoup n'en utilisent aucun. On peut le contrôler avec `#print axioms nom_du_theoreme`.

Avec une version plus ancienne de Lean, P16 peut demander de remplacer
`List.Sublist.cons_cons` par son ancien nom `List.Sublist.cons₂`.
