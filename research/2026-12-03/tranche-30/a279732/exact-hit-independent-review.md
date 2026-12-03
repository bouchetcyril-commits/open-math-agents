# A279732 : contrôle indépendant du rang exact proposé

Date : 3 décembre 2026. Relecture mathématique et calcul entier indépendant ;
aucune preuve Lean du rang exact n'est revendiquée dans cette note.

On conserve les définitions du dossier `forcing-lift.md` :
`T_k=k(k+1)/2`, `F_q=C+qA`, `g(K)=T_K+K`, et
`r_j=rem(j-C(r_(j-1)))`. Un décalage `h` désigne la transition de
`x_(h-1)` vers `x_h=K+h-F_q(x_(h-1))` ; l'état initial porte donc l'indice −1.

## 1. La propriété renforcée de la graine

Une évaluation récursive indépendante de A et C, puis une simulation directe
de chacun des 888 états initiaux, donnent :

- pour l'état initial 0, premier franchissement par égalité au décalage 0 ;
- pour chacun des états initiaux 1 à 887, premier franchissement par égalité
  au décalage 494, sans autre décalage possible ;
- le maximum de F_12 sur 0 à 888 est 681 ; la marge vaut
  `888−681−12·13−1=50`.

Le résultat est archivé dans `exact-hit-independent-check.json`. Il est plus
fort que le seul énoncé de la graine `Seed 12 888` : ce dernier ne fixe pas
le décalage de chaque trajectoire positive.

## 2. Transport du décalage unique

Supposons la graine de poids q≥1 en K et posons M=max F_q sur [0,K],
N=g(K), B=qK. Pour une trajectoire positive au niveau q−1, la preuve du
transport établit que son premier franchissement ne précède pas B. À l'étape
B−1, son état est donc strictement inférieur à N. La borne globale des coûts
donne en outre

`x_(B−1) ≥ N+B−1−(B+M) = N−M−1`.

Le nouvel état local `w_(−1)=x_(B−1)−T_K` satisfait ainsi

`K−M−1 ≤ w_(−1) < K`.

La marge de la graine implique `K−M−1≥q(q+1)>0`. Le cas initial nul du
niveau inférieur ne peut donc pas apparaître ici. L'identité exacte

`F_(q−1)(T_K+w)=qK+F_q(w)`

identifie ensuite le décalage global B+h au décalage local h. Si toutes les
trajectoires positives de la graine de poids q frappent au décalage H_q,
toutes celles du niveau q−1 frappent au décalage

`H_(q−1)=qK_q+H_q`, avec `K_(q−1)=g(K_q)`.

Les indices B−1 et H_q ne nécessitent donc aucune correction de ±1.

## 3. L'entrée canonique est positive

Cette étape ne nécessite pas le théorème antérieur sur la fenêtre d'un zéro.
Pour K≥34, posons u=r_(T_K−2). La borne canonique `T_(r_j)≤j` donne u<K.
Par conséquent

`C(u)^2≤32u≤32(K−1)<(K−1)^2`,

donc `C(u)<K−1`. Il en résulte

`T_(K−1)<T_K−1−C(u)<T_K`.

Le reste triangulaire de cette quantité est strictement positif. C'est
exactement `r_(T_K−1)`, l'état qui entre dans le bloc K ; il est aussi <K.

Tant que le processus local n'a pas franchi K, on a

`T_K+h−C(x_(h−1)) = T_(K−1)+(K+h−C(x_(h−1)))`.

La marge assure que la soustraction naturelle ne tronque pas. Les restes
canoniques suivent donc le processus local jusqu'au premier franchissement ;
un franchissement par égalité K donne alors le reste canonique 0.

## 4. Rang résultant et portée

Définir K_12=888 et H_12=494, puis, pour q de 12 à 1,

`K_(q−1)=K_q(K_q+3)/2`, `H_(q−1)=qK_q+H_q`.

Le rang exact proposé est

`J=T_(K_0)+H_0`, avec `r_J=0`.

Le calcul indépendant donne 10 847 chiffres pour K_0, 5 424 pour H_0 et
21 694 pour J. L'empreinte SHA-256 de l'écriture décimale de J, sans fin
de ligne, est :

`87d8eda4beda12a9f613200da276fadc04a402184df743b6c47831148613fdad`.

Le fichier `exact-hit-independent-rank.txt` contient cette écriture avec
une fin de ligne. Aucune trajectoire canonique jusqu'à J n'a été calculée.
La preuve repose sur un petit certificat universel et le transport exact.
Elle ne démontre ni l'existence de graines à poids arbitraires, ni une
infinité de zéros. Le certificat Lean actuellement en vérification ne
conclut qu'à l'existence d'un zéro dans le bloc K_0, pas encore à ce J précis.
