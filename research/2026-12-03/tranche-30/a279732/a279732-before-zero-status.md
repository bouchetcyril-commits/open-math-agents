# Coût avant le zéro A279732

3 décembre 2026. Le nouveau module `A279732BeforeZeroCost.lean` valide désormais en Lean l’identité `C(r_(J−1))=H`. Il importe `A279732DecimalZero` et n’altère aucun des modules antérieurs.

La preuve générique utilise seulement `K>0`, `H<K`, la borne `C(x)<K` pour `x≤K`, et `r_(T_K+H)=0`. La spécialisation emploie la graine exacte déjà certifiée. Aucun calcul de l’orbite au rang géant n’est effectué.

Ce contrôle remplace le statut « papier seulement » de cette identité dans la note antérieure `a279732-after-zero.md`. Il ne donne pas encore la valeur de `r_(J−1)` elle-même.

Audit : sortie0, 39.05s, aucun avertissement et trois axiomes standards. Manifeste, journal et reçu mémoire conservés à côté.
