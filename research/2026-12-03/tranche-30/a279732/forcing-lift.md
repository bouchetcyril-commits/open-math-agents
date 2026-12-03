# A279732 : transport exact de blocs forçants

3 décembre 2026. Nouvelle piste papier privée ; aucune compilation Lean ni
action externe. La réalisation de la récurrence A279732 est antérieure.
Le transport ci-dessous ne prétend pas résoudre l'infinité des retours nuls.

## 1. Coûts et propriété finie de forçage

Notons T_b=b(b+1)/2 et F_d=C+dA. La décomposition triangulaire donne

\[
 F_d(T_b+u)=(d+1)b+F_{d+1}(u),\quad0\le u\le b.
\tag{1}
\]

Les F_d sont positifs hors de 0 et F_d(0)=0. Posons
M_d(K)=max{F_d(u):0≤u≤K}.

Sous M_d(K)<K, définissons P_d(K) comme suit. Depuis chacun des états
initiaux x_{−1}∈{0,…,K−1}, itérer

\[
 x_h=K+h-F_d(x_{h-1}),\qquad h=0,1,2,…,
\tag{2}
\]

jusqu'au premier x_h≥K. La propriété P_d(K) dit que ce premier
franchissement est toujours une égalité x_h=K, jamais un dépassement.
Les états avant l'arrêt sont non négatifs car M_d(K)<K.
Le premier franchissement arrive au plus tard à h=M_d(K).
L'état initial 0 donne immédiatement x₀=K.

Pour d=0 et K≥1024, (2) est exactement la dynamique avant le premier
franchissement du bloc canonique [T_K,T_{K+1}), en identifiant le
reste non franchi à x_h. Si P₀(K) est vraie, l'état canonique à T_K−1
est l'un de ces états initiaux ; il y a donc un zéro dans ce bloc.
L'unicité de l'occasion de retour nul dans les grands blocs a été démontrée
et relue séparément dans `exact-zero-obstruction.md`.

## 2. Lemme de transport

**Lemme.** Soient d≥0 et K≥1 tels que

\[
 M_{d+1}(K)+(d+1)(d+2)+1\le K.                          \tag{3}
\]

Posons N=T_{K+1}−1=T_K+K. Alors

\[
 \boxed{\ P_{d+1}(K)\Longrightarrow P_d(N).\ }          \tag{4}
\]

**Preuve.** Écrivons M=M_{d+1}(K), B=(d+1)K et E=(d+1)(d+2).
Pour 0≤x≤N, sa décomposition x=T_b+u a b≤K et u≤K, donc

\[
 F_d(x)\le(d+1)K+M=B+M.                                \tag{5}
\]

La condition (3) implique K≥E+1≥2d+3. Ainsi N≥(d+2)K et
B+M≤(d+2)K−E−1<N. La dynamique (2) au niveau (d,N) reste
donc non négative avant son premier franchissement.

L'état initial 0 franchit à h=0 par égalité. Pour tout autre état, F_d>0,
donc x₀<N ; notons h*≥1 le premier franchissement. À toute étape précédente
d'offset non négatif, l'état est au moins N−B−M, par (5). En particulier

\[
 x_{h*-1}\ge N-B-M\ge T_K-(d+1)K\ge T_{K-d-2}.
\tag{6}
\]

La dernière inégalité utilise
T_K−T_{K-d-2}=(d+2)K−(d+2)(d+1)/2 et K≥E/2.
Les indices triangulaires sont naturels car K≥d+2.
La positivité des restes dans (1) donne alors

\[
 h*\ge F_d(x_{h*-1})\ge(d+1)(K-d-2)=B-E.              \tag{7}
\]

En réutilisant (5) à l'étape h*−1, y compris si cette étape est h=0,

\[
 x_{h*-1}\ge N+h*-1-B-M
 \ge N-E-M-1\ge N-K=T_K.                              \tag{8}
\]

Son indice triangulaire vaut donc K, puisque x_{h*-1}<N<T_{K+1}.
L'identité (1) entraîne F_d(x_{h*-1})≥B, donc h*≥B.
Cela exclut tout franchissement, même par dépassement, avant l'offset B.

À h=B−1, l'état est dans [T_K,N−1] : sa borne inférieure vaut
N−M−1≥T_K, par (3). Écrivons w_{−1}=x_{B−1}−T_K∈[0,K−1].
Tant que le prochain état n'a pas franchi N, l'identité (1) et le
changement h=B+τ donnent exactement

\[
 w_\tau=K+\tau-F_{d+1}(w_{\tau-1}).                    \tag{9}
\]

La condition (3) assure M<K, donc les w restent non négatifs avant
leur franchissement. La propriété P_{d+1}(K) force une égalité w=K
avant tout dépassement. Par (9), elle donne x=T_K+K=N, ce qui prouve (4).

## 3. La marge de transport se propage automatiquement

Supposons q≥1, P_q(K), et M_q(K)+q(q+1)+1≤K.
Après un transport, N=T_{K+1}−1 et

\[
 M_{q-1}(N)\le qK+M_q(K).
\]

Si q≥2, la marge nécessaire au transport suivant satisfait

\[
 M_{q-1}(N)+(q-1)q+1
 \le(q+1)K-2q\le N.
\]

En effet K≥q(q+1)+1≥2q, donc N=K(K+3)/2≥(q+1)K.
On peut donc itérer q fois sans calculer d'autres maxima.

Avec g(K)=T_{K+1}−1, une seule graine certifiée donne

\[
 \boxed{\ P_D(K)\text{ et }M_D(K)+D(D+1)+1\le K
 \Longrightarrow P_0(g^D(K)).\ }                     \tag{10}
\]

Pour D≥1 et les graines ci-dessous, g^D(K)≥1024 : la suite canonique
possède donc un véritable zéro dans le bloc d'indice g^D(K), sans
calculer les étapes antérieures. L'existence est certifiée dans le bloc ;
le rang précis du zéro n'est pas nécessairement identifié.

## 4. Graines testées, pas famille infinie démontrée

Le programme `weighted-seeds.py` calcule les coûts par la somme pondérée
des chiffres triangulaires et transporte tous les états restants. Une
trajectoire qui franchit par égalité est retirée ; un seul dépassement
réfute P_d(K). Le test porte sur de petits automates, pas sur un préfixe
de la suite canonique. Il fournit notamment :

| D | K | M_D(K) | K−M_D(K)−D(D+1)−1 |
|---:|---:|---:|---:|
| 1 | 110 | 47 | 60 |
| 2 | 126 | 74 | 45 |
| 3 | 101 | 81 | 7 |
| 4 | 235 | 161 | 53 |
| 5 | 201 | 161 | 9 |
| 6 | 311 | 240 | 28 |
| 7 | 429 | 313 | 59 |
| 8 | 451 | 359 | 19 |
| 9 | 517 | 417 | 9 |
| 10 | 632 | 513 | 8 |
| 11 | 723 | 582 | 8 |
| 12 | 888 | 681 | 50 |

Les calculs ont trouvé trois graines par poids D≤12 ; la table n'en
retient qu'une. Ils ne constituent pas une preuve d'existence de graines
pour tout poids. Le cas D=12 permettrait, après validation indépendante
du certificat et du lemme, de localiser un zéro dans le bloc d'indice
g^12(888), sans parcourir sa taille astronomique.

Le vrai objectif restant est une famille de graines (D,K_D) pour des
poids D non bornés, satisfaisant la marge (3). Les exemples suggèrent
K_D de taille quadratique, mais aucun schéma uniforme n'est démontré.

## 5. Une abstraction trop générale est fausse

On ne peut pas obtenir les blocs forçants à partir de la seule petitesse
du coût. Pour un coût périodique f(x)=1 aux entiers pairs et 4 aux impairs,
la dynamique x_h=K+h−f(x_{h−1}) ne possède aucun bloc forçant pour K
assez grand. Si K est pair, un état initial de coût1 donne successivement
K−1,K−3,K−2,K+2. Si K est impair, un état initial de coût4 donne
K−4,K−3,K+1. Aucun de ces parcours ne rencontre K avant de le dépasser.
On peut poser f(0)=0 sans modifier ces contre-exemples pour K≥8.

Ce coût est borné, donc sous-linéaire. Le transport (4) utilise au contraire
l'identité triangulaire exacte (1), qui n'existe pas dans ce contre-modèle.
Les données finies ne permettent toujours pas de conclure à l'infinité
des zéros d'A279732.
