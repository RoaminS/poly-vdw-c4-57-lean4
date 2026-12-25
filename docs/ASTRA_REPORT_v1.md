> *Packaging note:* Archived mission research report from the autonomous run (`2026-12-25`). The canonical build, audit, and comparator records are bundled in [`audit/lean_audit_result.json`](../audit/lean_audit_result.json), [`audit/final_gate.json`](../audit/final_gate.json), and [`audit/cold_build_and_comparator.log`](../audit/cold_build_and_comparator.log); internal exploratory workspace logs/scripts (`logs/probe_v1.jsonl`, `logs/tile_v1.txt`, `logs/upstream_v1.json`, `scripts/*.py`) remain outside this verification repository.

# Mission 49 · Coefficient quadratique à quatre couleurs

## Résultat mathématique

La plus petite constante réelle admissible est 57. Le mot carré à 57 positions impose la borne inférieure. L'argument de projection avec exclusion des blocs donne la borne supérieure sur tous les couples entiers non nuls. Le seul objectif exporté est `Arxiv2611_14913.optimal_coefficient_eq_57`. La réponse concrète remplace le trou de valeur du fichier amont, sans changer les trois définitions.

## Provenance

- [Formal Conjectures, question amont](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2611.14913/PolynomialVanDerWaerden.lean), objet Git `996ee90cf9de9a888b016ad1418a9a16f3ce57f5`. Le statut amont observé est `research open` au 25 décembre 2026.
- [Kumthekar, Gasarch, Regli et Whitehouse, arXiv:2611.14913](https://arxiv.org/abs/2611.14913), théorème 4.3. Les 715 sommets et 4 864 arêtes du rectangle original donnent une portée de `64E + 10F`. La projection perd les arêtes dégénérées pour huit rapports.
- [O’Neill, Kirkby et Astra, 25 novembre 2026](https://charlesponeill.com/maths-releases/quadratic-differences/). Cette prépublication donne déjà 57 et une inégalité plus forte avec 39 devant `F`. La présente preuve reprend l'idée de réseau grossier et utilise des certificats distincts sur des blocs entiers. Aucune revendication de priorité pour la résolution mathématique.
- Lean 4.36.0, Mathlib selon le manifeste figé (`fc4f59e5`). Aucun import de modèle de performance dans `Challenge.lean`. La décision sur les entiers naturels a suffi, sans modifier les instances de calcul.

## Expériences hors noyau

Les 17 sondes Z3 4.12.5 exécutées durant la recherche exploratoire ont vérifié l'existence d'un coloriage en `W − 1` et l'insatisfaisabilité en `W`. La réduction par `g = pgcd(e + f, 2e)` utilise les classes de résidus, toutes les différences étant divisibles par `g`. Ces valeurs auxiliaires n'ont pas toutes été formalisées.

| `(e, f)` | `W` | `(W − 1) / (e + f)` |
|---|---:|---:|
| (1,0) | 58 | 57 |
| (1,1) | 97 | 48 |
| (1,2) | 82 | 27 |
| (1,3) | 81 | 20 |
| (1,4) | 75 | 74/5 |
| (1,5) | 89 | 44/3 |
| (1,6) | 73 | 72/7 |
| (1,7) | 49 | 6 |
| (1,8) | 53 | 52/9 |
| (2,1) | 49 | 16 |
| (3,1) | 33 | 8 |
| (3,2) | 63 | 62/5 |
| (4,1) | 118 | 117/5 |
| (5,1) | 93 | 46/3 |
| (5,2) | 146 | 145/7 |
| (2,3) | 41 | 8 |
| (0,1) | 5 | 4 |

La vérification de la tuile `8 × 16` montre pourquoi un graphe paramétrique sans identifications ne suffit pas près de l'axe. Lorsque `7E > 65F`, les pas de module au moins huit dépassent la portée. L'argument sur les fibres est indispensable à cette stratégie.

## Certificats et réduction de taille

La recherche finale utilise un choix de sommet avec simulation des implications forcées. L'ordre des branches est heuristique. La vérification est exacte. Une première expérience de comptage avec un tableau de taille 15 a produit une réponse erronée sur le rectangle proche. Cette expérience est écartée. La représentation corrigée réserve 20 cases pour quatre classes de longueurs inégales. La recherche finale et les deux relectures ne font aucune hypothèse de validité sur ce comptage exploratoire.

Les arbres binaires contiennent 3 074 290 nœuds, dont 2 371 fins par bloc. La compilation utilise des masques d'entiers naturels, 2 462 nœuds explicites et 1 761 sous-arbres encodés en base 16 384. Les groupes de modules limitent le parallélisme du build. Les tactiques de génération fournissent uniquement la réflexivité de 1 ou de true au noyau, qui doit effectuer la conversion correspondante. Aucun oracle externe ne certifie une égalité Lean.

Le vérificateur de `deliverable/` a également été relancé depuis une copie isolée sans les sources ni les journaux. Les sorties concordent. Les huit mutations sont rejetées. Les 4 096 fenêtres et 554 essais du test évolutif complètent la récurrence formelle. Les scripts exploratoires de recherche et de génération restent hors base de confiance.

## Vérification

- `lake build Challenge Solution` et `lake comparator --config comparator.json` pour la certification formelle en Lean 4.
- `python3 -I -B deliverable/verify_v1.py` pour la vérification autonome hors noyau des certificats binaires.

Voir [`PROOF_v1.md`](PROOF_v1.md) et [`REVIEW_v1.md`](REVIEW_v1.md) pour le raisonnement et les deux relectures automatisées internes.

## Audit final du 25 décembre 2026

**SOLVED_PRIMARY** selon le contrat local. L'énoncé est exactement `IsLeast {C : ℝ | IsLinearCoefficient C} 57`. La comparaison initiale avec isolation a échoué faute de `bwrap`. La reprise automatique avec `--inadvisably-no-sandbox` a été acceptée par le noyau Lean par défaut. Cette réserve empêche de présenter le résultat Colab comme une certification isolée Palomar (la vérification isolée Bubblewrap est effectuée séparément par la CI Palomar).

Le build final froid, sans cibles, a été effectué avec `force_clean_cache` activé et `warm_cache_hit` faux. La compilation de 18 467 tâches était terminée avant le relevé à 499 secondes. La durée distante totale avec téléchargement, audit et comparaison est de 1 842,42 secondes, soit 30 min 42 s.

| Contrôle | Résultat |
|---|---|
| Lake, audit, comparateur | 0 / 0 / 0 |
| Axiomes de la cible | `propext`, `Classical.choice`, `Quot.sound` |
| Avertissements de preuve | 0 |
| Trou dans le théorème de référence | 1 dans `Challenge.lean`, aucun dans les définitions |
| Sceaux | 3 sur 3 |
| Session `cpu-highmem` | 0,20 CU consommée, arrêt confirmé, 0 affectation active |

Les comptes rendus directs sont archivés dans [`audit/lean_audit_result.json`](../audit/lean_audit_result.json), [`audit/cold_build_and_comparator.log`](../audit/cold_build_and_comparator.log) et [`audit/final_gate.json`](../audit/final_gate.json).
