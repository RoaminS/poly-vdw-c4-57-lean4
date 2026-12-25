> *Review disclosure:* Internal read-only review conducted by two automated AI reviewer sessions (OpenAI GPT-6.3 Astra in Codex) directed by Romain Kocupyr on `2026-12-25`; no external human peer review has taken place prior to submission. The final build verdict is archived in [`audit/final_gate.json`](../audit/final_gate.json) and [`audit/lean_audit_result.json`](../audit/lean_audit_result.json).

# Deux revues adverses indépendantes

Les deux relecteurs automatisés ont travaillé en lecture seule le 25 décembre 2026. Ils n'ont modifié ni les preuves ni les résultats. Ces revues sont distinctes de la validation par le noyau et de la comparaison des énoncés.

## Revue mathématique

Avis favorable. Le premier relecteur a contrôlé la portée du modèle, la borne inférieure, les huit rapports singuliers, les deux axes, la frontière `E = 2F`, les signes et l'argument de propagation. Il a examiné les 16 classes de coordonnées modulo 4 et les 14 640 couples signés non nuls de la boîte de rayon 60. Il a reconstruit les graphes, contrôlé `PolyVdW/Data.lean` et rejoué les arbres par masques. Les trois empreintes scellées concordaient. La demande rédactionnelle de préciser la parité des points est appliquée dans [`PROOF_v1.md`](PROOF_v1.md).

## Revue des certificats et des hypothèses de confiance

Avis favorable. Le deuxième relecteur a exécuté le vérificateur indépendant (`deliverable/verify_v1.py`) et examiné `splitNode`, `checkRun` et `ofAudit`. Une comparaison par positions des entiers binaires, des racines `splitNode` et des flux `byRun` de 14 bits a confirmé le recouvrement exact, sentinelles comprises. Les dix tables d'adjacence, le mot inférieur, les 24 permutations et les 180 blocs concordaient. Huit mutations rejetées. Les contrôles de fenêtres restent des tests finis. Les empreintes sont calculées sous locale C.

## Suites

Les deux revues ont précédé le build final. Son verdict est consigné séparément dans [`audit/final_gate.json`](../audit/final_gate.json) et [`audit/lean_audit_result.json`](../audit/lean_audit_result.json).
