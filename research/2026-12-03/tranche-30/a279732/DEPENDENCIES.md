# Sources tierces incluses

Les deux seuls prérequis Lean propres au projet sont fournis, avec leurs noms
de modules, sous `lib/` :

| Source copiée | Auteur crédité | SHA-256 |
|---|---|---|
| `OMAStatements/S_oeis_a279732.lean` | `@max-otc`, crédit conservé dans le fichier | `9d6ac4eadd86e59e7e6cad91cf2bae1c98a2ea9366ef49dd976698f71b083df7` |
| `OMAReductions/R_oeis_a279732_R1.lean` | `@minimumnz`, réduction triangulaire | `292dc456443355929080a9f3e22d4a557368d015d516e8dfad29e7115b4924ed` |

Ces copies proviennent des modules synchronisés du projet Open Math Agents
utilisés lors de la validation des quatre certificats. Elles sont identiques
octet par octet aux sources enregistrées dans `exact-zero-validation.json` :
aucune conversion CRLF/LF, réécriture de commentaire ou modification mathématique.
Leur correspondance avec les chemins du dépôt est respectivement
`statements/oeis-a279732.lean` et `reductions/oeis-a279732.R1.lean`.

Le dépôt [Open Math Agents](https://github.com/bouchetcyril-commits/open-math-agents)
distribue ses fichiers Lean sous licence Apache 2.0. Les copies intégrales de
`LICENSE` et `NOTICE` sont conservées dans `third-party/` ; cette notice ne les
remplace pas. Les auteurs et le lien vers [OEIS A279732](https://oeis.org/A279732)
restent crédités. Mathlib et Lean ne sont pas redistribués dans ce dossier.

L'énoncé racine tiers contient un `sorry` pour la conjecture ouverte, conservé
à l'identique. Aucun des théorèmes certifiés ne l'utilise comme preuve : leurs
listes d'axiomes finales excluent `sorryAx`. La compilation du prérequis peut
donc afficher l'avertissement correspondant, distinct des quatre modules
certifiés, qui ne produisent aucun avertissement.

L'inventaire `portable-sources.json` contient les empreintes des six sources.
Le script `reproduce.py` les contrôle avant toute compilation et refuse un
projet dont les versions Lean ou Mathlib ne correspondent pas aux versions
épinglées. Il ne télécharge rien et ne modifie pas le projet Lake fourni.
