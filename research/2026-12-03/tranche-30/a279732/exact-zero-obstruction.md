# A279732 : ce qui force, ou ne force pas, un zéro exact

3 décembre 2026. Recherche privée sur papier, accompagnée de deux tests finis
ciblés. Pas de nouvelle compilation Lean, de réservation ou de publication.
Les sources primaires et les notes antérieures sont recensées dans
`triangular-recurrence-bounds.md`. La réalisation de la récurrence est déjà
connue ; aucune priorité historique n'est revendiquée pour ces observations.

## 1. Récurrence exacte

Pour T_b=b(b+1)/2, les fonctions A,C sont définies par A(0)=C(0)=0 et

\[
 A(T_b+u)=b+A(u),\qquad C(T_b+u)=b+C(u)+A(u),\qquad0\le u\le b.
\]

La suite canonique part de r₀=0 et satisfait

\[
 j-C(r_{j-1})=T_{h_j}+r_j,\qquad 0\le r_j\le h_j.
\]

On utilise les bornes déjà prouvées C(x)²≤32x et T_{r_j}≤j.
La conjecture demande que r_j=0 pour des indices arbitrairement grands.

## 2. Il n'existe aucun plateau du coût C

Les différences consécutives peuvent être décrites sans approximation.
Pour calculer C(x+1)−C(x), descendre dans les restes triangulaires de x,
tant que l'incrément ne franchit pas le bord du bloc courant.
Notons ℓ le nombre de niveaux extérieurs ainsi conservés.

Si l'on atteint le reste 0 sans retenue, alors

\[
 A(x+1)-A(x)=1,\qquad C(x+1)-C(x)=\ell+1>0.             \tag{2}
\]

Sinon, la première retenue apparaît au nombre T_b+b=T_{b+1}−1,
avec b≥1. À ce niveau, les différences de A et C sont
1−A(b) et 1−A(b)−C(b). Chacun des ℓ niveaux extérieurs ajoute
encore la différence de A à celle de C. Par conséquent

\[
 \begin{aligned}
 A(x+1)-A(x)&=1-A(b),\\
 C(x+1)-C(x)&=-C(b)-(\ell+1)(A(b)-1)<0.                 \tag{3}
 \end{aligned}
\]

Les décompositions descendent strictement, donc ces deux cas sont exhaustifs.
Comme A(b),C(b)≥1 pour b≥1, l'inégalité stricte de (3) est justifiée.

En particulier C(x+1)≠C(x) pour tout x. Une hausse vaut au moins 2
pour x≥1 ; le seul cas de hausse 1 est x=0. Une baisse vaut exactement −1
si b=1 ; si b≥2, elle est au plus −3.

Conséquence négative précise : on ne peut pas obtenir des zéros en plaçant
les deux restes précédents dans une longue plage constante de C. Il n'y
a même pas deux valeurs consécutives de même coût. Cela n'exclut pas les
égalités C(x)=C(y) pour des arguments non consécutifs.

## 3. Un grand bloc n'offre qu'une seule occasion de retour nul

**Proposition.** Pour k≥1024, le bloc d'indices [T_k,T_{k+1}) contient
au plus un zéro. S'il existe, il se situe au premier franchissement de T_k.

Posons H=ceil(√(32k)). Il existe un premier indice j=T_k+h, 0≤h≤H,
tel que j−C(r_{j−1})≥T_k. Tous les restes des indices inférieurs
à T_{k+1} sont ≤k et ont coût≤H.

À l'étape j−1, l'indice triangulaire est au plus k−1. En posant
s=r_{j−1}, on obtient

\[
 s\ge j-1-H-T_{k-1}\ge k-H-1\ge k/2\ge512.
\]

La dernière borne utilise √(32k)≤k/4 pour k≥512, donc
H+1≤k/4+2≤k/2. Puis T₃₁=496≤s implique C(s)≥31,
et le franchissement donne h≥C(s)≥31.

À cette première étape, le quotient est k et 0≤r_j≤h. Si, pour un
offset h≥30, le quotient est k et r_j≤h, alors

\[
 C(r_j)^2\le32h<(h+1)^2,
\]

car (h+1)²−32h=h(h−30)+1>0. L'étape suivante a donc

\[
 j+1-C(r_j)=T_k+(h+1-C(r_j)),\qquad
 0<h+1-C(r_j)\le h+1\le k,
\]

tant que j+1<T_{k+1}. Son quotient reste k et son reste est strictement
positif. L'induction couvre toute la fin du bloc. Avant j, un zéro de
quotient k est exclu par définition de j, et un zéro d'un quotient inférieur
est aussi impossible : l'entier décomposé est au moins T_k−H>T_{k−1}
pour k≥1024. La proposition est démontrée.

Cette preuve corrige une tentation : espérer qu'un petit reste positif au
premier franchissement sera annulé plus tard dans le même grand bloc.
Il ne le sera jamais. L'infinité recherchée équivaut donc à l'existence
d'une infinité de franchissements dont le dépassement vaut exactement 0.

## 4. Le déficit exact au franchissement

Toujours pour k≥1024, le quotient à j−1 vaut exactement k−1, puisque
j−1−C(r_{j−2})≥T_k−1−H≥T_{k−1} et qu'il est strictement inférieur à T_k.
Posons t=r_{j−2} et d=k−1−s. La récurrence donne

\[
 s=k+h-1-C(t),\qquad d=C(t)-h\ge0,
\]

puis

\[
 \boxed{\ r_j+d=C(t)-C(s).\ }                         \tag{4}
\]

Ainsi un zéro correspond exactement à C(t)−C(s)=d. L'égalité des deux
coûts est une condition suffisante, mais non nécessaire : elle force d=0
et r_j=0. Les estimations de petits restes ne contrôlent pas l'égalité (4).

## 5. Configurations finies vérifiées et limites des voies testées

Les scripts `exact-zero-probes.py` et `exact-zero-window-forcing.py`
enregistrent les données complètes dans les JSON homonymes. Le premier
rejoue seulement les 20000 étapes déjà utilisées pour vérifier l'indexation ;
il n'étend pas le recensement canonique. Le second transporte tous les
états locaux possibles des blocs k=16,…,256, sans prétendre qu'ils sont
tous atteints par le préfixe canonique.

### Un reste 1 n'impose pas de zéro rapide

Exemple canonique exact : k=8, T_k=36, premier franchissement j=39.
On a h=3, s=3, t=5, C(s)=2, C(t)=7 et r₃₉=1. Les restes jusqu'à
la fin du bloc sont

\[
 (r_{39},…,r_{44})=(1,3,3,4,3,6).
\]

Même échec pour k=17 à j=159 et k=18 à j=177, données complètes dans
`exact-zero-probes.json`. Ces exemples réfutent une implication universelle
sur les petits blocs ; la proposition de la section 3 décrit tous les grands.

### Synchronisation et retour nul sont deux propriétés différentes

Au début de chaque bloc, on autorise chaque état initial e∈{0,…,k−1}
à l'instant T_k−1. Cet ensemble contient l'état canonique, par T_{r_i}≤i.
On suit chaque trajectoire en conservant séparément le booléen « un zéro
a déjà été rencontré » ; fusionner seulement les états aurait perdu cette
information.

- k=21 : toutes les trajectoires finissent au même état 12, mais l'état
  initial 1 ne rencontre aucun zéro dans le bloc. La synchronisation seule
  ne force donc pas un retour nul dans ce bloc.
- k=104 : toutes les 104 trajectoires rencontrent un zéro, mais les états
  finaux possibles sont 80 et 87. Un zéro forcé ne nécessite donc pas une
  synchronisation avant la fin du bloc.
- Sur les 241 blocs examinés, seuls k=90 et k=104 forcent un zéro pour
  **tous** les états initiaux. Les premiers offsets de retour possibles
  sont respectivement {0,12,16,18,21} et {0,15,17,18,20}.
- Aucun bloc testé n'impose un instant unique où tous les états sont
  simultanément nuls. Cela est compatible avec les deux exemples précédents.

Une infinité de tels blocs forçants suffirait à résoudre la conjecture.
Aucune famille infinie n'est démontrée, et ces deux petits cas ne justifient
aucune conjecture de distribution ou d'indépendance.

## Bilan

La question exacte est désormais localisée au seul dépassement du premier
franchissement. Les plateaux du coût sont impossibles, les petites valeurs
positives ne se réparent pas dans le bloc, et la synchronisation ne suffit
pas. Il reste à contrôler l'identité entière (4), ou à construire une
famille infinie de fenêtres qui forcent sa réalisation. Aucun contre-exemple
à l'infinité des zéros n'est obtenu.

Un résultat positif séparé, `terminal-contraction.md`, améliore la borne
de la sous-suite de petits restes à O((log log j)^(3/2)). Il reste une
estimation quantitative, distincte d'une preuve de zéros exacts.
