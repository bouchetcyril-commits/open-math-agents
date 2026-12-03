# A379505 sur les nombres pratiques

3 décembre 2026. Démonstration sur papier. Pour tout nombre pratique $n$, le nombre de partitions comptées par A379505 vaut $1$ exactement lorsque $n$ est une puissance de deux. On obtient aussi une borne inférieure explicite lorsque plusieurs facteurs premiers impairs interviennent.

## Ce que l’on compte

On prend tous les diviseurs positifs de $n$, auxquels on ajoute un second 1. On compte les partitions de ce multiensemble en deux parties de même somme, sans distinguer leur ordre ni les deux copies de 1. Pour $n>1$, on peut identifier chaque partition à la partie qui contient $n$. La conjecture d’Antti Karttunen porte sur tous les entiers positifs. Le résultat ci-dessous en traite une classe infinie. [OEIS A379505](https://oeis.org/A379505)

Écrivons `σ(n)` pour la somme des diviseurs. Si un premier impair divise $n$ à un exposant impair, `σ(n)` est paire, donc la somme totale `σ(n)+1` est impaire et le nombre de partitions vaut zéro. Si $n=1$, il existe exactement une partition, qui met un 1 de chaque côté. Pour $n=2^a$, avec $a≥1$, tous les termes autres que $n$ ont ensemble pour somme $n$. Il existe donc exactement une partition.

## Une construction de partitions distinctes

Il reste à traiter les nombres pratiques pairs de la forme

$$
n=2^a\prod_{i=1}^{r}p_i^{2e_i},\qquad 3\le p_1<\cdots<p_r,\quad a,e_i\ge1.
$$

Nous montrons que **leur nombre de partitions est au moins $2^r$**. Posons $N_0=2^a$ et $N_i=N_{i-1}p_i^{2e_i}$. Le critère de Stewart et Sierpiński donne $p_i≤σ(N_{i-1})+1$ pour chaque $i$. [Pollack et Thompson, *Practical pretenders*, p. 652, formule (1.2)](https://publi.math.unideb.hu/paper/1792/download/)

Voici pourquoi ce critère donne la couverture nécessaire. Si les diviseurs distincts de $M$ représentent toutes les sommes entières de 0 à $σ(M)$, si $p∤M$ et si $p≤σ(M)+1$, alors ceux de $Mp^j$ représentent toutes les sommes de 0 à $σ(Mp^j)$. En effet, au moment d’ajouter les diviseurs de la forme $p^j d$, les précédents représentent déjà les entiers de 0 à $S=σ(M)(1+p+⋯+p^{j-1})≥p^j-1$. Les nouveaux diviseurs ajoutent chaque multiple $c p^j$, avec $0≤c≤σ(M)$. Les intervalles obtenus se touchent ou se suivent sans trou. L’écriture binaire amorce l’induction à $N_0$.

Répartissons les diviseurs en $r+1$ blocs. Le premier contient les puissances de deux et le 1 supplémentaire. Pour $i≥1$, le bloc de plus grand facteur premier $p_i$ est exactement $p_i\,\mathrm{div}(M_i)$, où $M_i=N_{i-1}p_i^{2e_i-1}$. Les blocs sont disjoints et couvrent tout le multiensemble.

Le premier bloc se partage en deux moitiés de même somme en mettant $2^a$ seul d’un côté. Dans le bloc $i≥1$, $σ(M_i)$ est paire puisque $1+p_i+⋯+p_i^{2e_i-1}$ compte un nombre pair de termes impairs. Par la couverture précédente, certains diviseurs distincts de $M_i$ ont pour somme $σ(M_i)/2$. En les multipliant par $p_i$, on obtient une moitié du bloc, et le complément en est l’autre moitié.

Fixons un tel partage dans chaque bloc. Dans le dernier, choisissons le côté contenant $n$. Chacun des $r$ autres blocs laisse deux possibilités pour compléter ce côté. Deux choix différents produisent des parties différentes, comme le montre leur intersection avec le premier bloc où les choix divergent. Dans le bloc des puissances de deux, la présence de $2^a$ les distingue même avec les deux 1 indistinguables. On obtient donc les $2^r$ partitions annoncées.

## Ce qui reste ouvert

Pour $n≥2$ et $σ(n)$ impaire, la partie contenant $n$ doit encore recevoir la somme $T=(σ(n)+1)/2-n$. Si $σ(n)=2n-1$, on a $T=0$ et l’unique possibilité est la partie $\{n\}$. Si $σ(n)=2n+1$, on a $T=1$ et l’unique possibilité est $\{n,1\}$. Si $n$ est impair et $σ(n)=2n+3$, on a $T=2$ et seule $\{n,1,1\}$ convient. La conjecture générale exclurait donc entre autres l’existence d’un nombre presque parfait autre qu’une puissance de deux.

On voit directement pourquoi la construction précédente laisse cet obstacle entier. Si $n=2^a m^2$ avec $m>1$ impair est presque parfait, tout premier $p\mid m$ satisfait $p>2^{a+1}$. En effet, pour $p<2^{a+1}$, le diviseur $2^a p^2$ est abondant, puisque

$$
σ(2^a p^2)-2^{a+1}p^2=(2^{a+1}-p)(p+1)-1>0.
$$

Tout multiple d’un entier abondant est abondant, par monotonie du rapport $σ(n)/n$ pour la divisibilité. Le cas d’égalité $p=2^{a+1}$ est impossible. En particulier, le premier facteur impair viole déjà le critère pratique. La question générale des nombres presque parfaits reste ouverte dans les travaux consultés. [Antalan et Dris, version du 5 février 2017](https://arxiv.org/abs/1602.04248)

La construction par blocs est une déduction du critère classique. La formalisation de l’énoncé Left to Solve est créditée à @derdennis123. La classification de tous les nombres pratiques reste démontrée sur papier. Le 3 décembre à 12 h 57, le contrôleur officiel a accepté la classification complète de tous les entiers de la forme $2^a p^b$, où $p$ est premier impair. Pour cette famille, la partition est unique exactement lorsque $b=0$. [Réduction Lean](https://github.com/bouchetcyril-commits/open-math-agents/blob/e17b29a3c63363a2220570d89b06322b859510d1/reductions/oeis-a379505.R1.lean)
