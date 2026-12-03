# Un rang exact pour un reste nul de la récurrence A279732

3 décembre 2026. La réduction de minimumnz associe à la suite strictement croissante A279732 des coûts triangulaires $A,C$ et des restes $r_j$. Le résultat ci-dessous concerne ces restes. L'identification de tous les stades avec la suite gloutonne et l'infinité des retours sont deux questions distinctes de la réduction d'origine.

Posons $T_k=k(k+1)/2$, $g(k)=T_k+k$. Partons de $K_{12}=888$ et $H_{12}=494$. Pour $q=12,11,\ldots,1$, posons

$$
 K_{q-1}=g(K_q),\qquad H_{q-1}=qK_q+H_q .
$$

Alors, pour $J=T_{K_0}+H_0$, on a **$r_J=0$**. Les 21 694 chiffres décimaux de $J$ figurent dans `rang-exact-decimal.txt`. Leur SHA-256, calculé sur les chiffres ASCII sans saut de ligne, est `87d8eda4beda12a9f613200da276fadc04a402184df743b6c47831148613fdad`.

## Pourquoi l'offset est déterminé

1. À poids 12, le coût $F_{12}(x)=C(x)+12A(x)$ est au plus 681 jusqu'à 888. Pour chacun des 887 états initiaux $x_{-1}=1,\ldots,887$, la trajectoire $x_h=888+h-F_{12}(x_{h-1})$ atteint la frontière pour la première fois au même instant, $h=494$, avec $x_{494}=888$. L'état initial zéro atteint la frontière à l'instant zéro. Deux programmes indépendants ont vérifié ces quantifications finies.
2. Supposons établi l'offset unique pour les états positifs d'un bloc de poids $q\ge1$ et d'indice $K$. Dans le bloc relevé $N=T_K+K$, posons $B=qK$, $E=q(q+1)$, $M=\max_{x\le K} F_q(x)$. Le lemme de transport et sa condition $M+E+1\le K$ excluent tout franchissement avant l'offset $B$ pour une entrée positive. En effet, si $h_*$ est le premier franchissement, $h_*\ge1$ par positivité du coût, puis les deux estimations du lemme donnent $h_*\ge B-E$ et $h_*\ge B$. Les formules détaillées figurent dans `forcing-lift.md`.
3. À l'offset $B-1$, l'état du petit bloc, $w_{-1}=x_{B-1}-T_K$, appartient à $[K-M-1,K-1]$. La borne inférieure est au moins $E>0$. Le cas particulier de l'état initial zéro ne peut donc intervenir dans le petit bloc. Pour les étapes suivantes, $F_{q-1}(T_K+w)=B+F_q(w)$ identifie les deux dynamiques avec décalage $B$. L'offset unique du grand bloc vaut donc $qK+H_q$. La condition de marge se propage à chaque relèvement.
4. Il reste à vérifier l'état entrant de la trajectoire canonique. Pour $K\ge34$, on a $r_{T_K-2}<K$ puisque $T_{r_j}\le j$. La borne $C(x)^2\le32x$ donne $C(r_{T_K-2})<K-1$. Ainsi $T_{K-1}<T_K-1-C(r_{T_K-2})<T_K$. Son reste triangulaire, $r_{T_K-1}$, est strictement positif. Appliqué à $K_0$, le transport fixe alors l'instant du premier franchissement. L'égalité à la frontière produit précisément $r_{T_{K_0}+H_0}=0$.

## Contrôles indépendants

`rang-exact.py` reproduit le calcul fini et la construction décimale. Il compare aussi trois prédictions de la même formule à un parcours direct de la récurrence depuis $r_0=0$. Les résultats détaillés sont dans `rang-exact.json`. La graine de poids 1 et d'indice 187 prédit, par exemple, $r_{157806718}=0$, entre les restes 17749 et 224. La relecture et le second calcul de $J$ figurent dans `exact-hit-independent-review.md` et `exact-hit-independent-check.json`.

Le 3 décembre 2026, le noyau Lean a vérifié le théorème sans hypothèse supplémentaire, puis l’égalité exacte entre la formule de $J$ et le littéral de 21 694 chiffres. On peut reproduire les deux contrôles à partir des sources. [Instructions et empreintes](REPRODUCTION.md)
