# MO255634 — Pourquoi la constante doit dépendre de l’espace

3 décembre 2026, heure de Paris. Démonstration sur papier pour la question de Ben W. La constante uniforme recherchée dans la réduction peut dépendre de l’exposant et de l’espace de Banach. L’exemple ci-dessous montre que la dépendance en l’espace est indispensable, même en fixant l’exposant. [Question originale](https://mathoverflow.net/questions/255634)

Fixons $1<p<r<\infty$ et un réel $D\ge1$. Sur $\ell_p$ posons
$$
\|u\|_D=\inf_{u=b+c}\big(\|b\|_1+D\|c\|_p\big),\qquad b\in\ell_1,\quad c\in\ell_p.
$$
L’inégalité triangulaire découle de l’addition des décompositions. Comme $\|u\|_p\le\|u\|_D\le D\|u\|_p$, la nouvelle norme est complète. Chaque vecteur de la base canonique a pour norme un. Soit $X_D=(\ell_p,\|\cdot\|_D)\oplus_\infty\ell_r$ et soit $T_D(u,v)=(0,u)$, où la seconde coordonnée utilise l’inclusion $\ell_p\subset\ell_r$. Cet opérateur a norme un et envoie les vecteurs $(e_n,0)$ sur une suite séparée. Il est donc non compact.

**Proposition.** $T_D\in\mathcal A_{4D}(X_D)$, tandis que $T_D\notin\mathcal A_C(X_D)$ pour tout $0<C<D$.

### Appartenance avec la constante $4D$

Soit $(u_n,v_n)$ une suite de la boule unité. Chaque coordonnée scalaire est bornée. Une extraction diagonale fournit une sous-suite convergente coordonnée par coordonnée dans les deux composantes. Formons des différences de termes consécutifs disjoints de cette sous-suite, $(h_j,k_j)$. Les deux composantes convergent coordonnée par coordonnée vers zéro, avec $\|h_j\|_p,\|k_j\|_r\le2$.

Après extraction supplémentaire il existe des intervalles finis successifs $I_j$ tels que
$$
\|h_j-h_j\mathbf1_{I_j}\|_p+\|k_j-k_j\mathbf1_{I_j}\|_r\le2^{-j},\qquad j\ge1.
$$
On choisit d’abord l’indice de la paire assez tard pour rendre les coordonnées antérieures négligeables, puis la fin du bloc pour rendre les deux queues négligeables. Les blocs tronqués ont encore norme au plus deux dans leurs espaces respectifs.

Additionnons $m$ différences et divisons par $(2m)^{1/p}$. Les $2m$ coefficients initiaux ont norme $\ell_p$ exactement un. La première composante du témoin a norme dans $X_D$ au plus $D(2m^{1/p}+1)/(2m)^{1/p}\le 3D$. La seconde a norme au plus $(2m^{1/r}+1)/(2m)^{1/p}$, qui tend vers zéro. L’image par $T_D$ satisfait la même dernière borne, puisque $\|h_j\mathbf1_{I_j}\|_r\le\|h_j\mathbf1_{I_j}\|_p\le2$, et que les blocs sont disjoints. Un choix assez grand de $m$ donne une image de norme strictement inférieure à toute précision positive prescrite et un témoin de norme au plus $4D$.

### Obstruction à toute constante inférieure à $D$

Testons la seule suite $(e_n,0)$, et normalisons tout témoin $a$ par $\|a\|_p=1$. La norme de son image est $\|a\|_r$, qui majore $\|a\|_\infty$. Choisissons une précision au plus $D^{-1/(p-1)}$. Tout témoin admissible doit alors vérifier $D\|a\|_\infty^{p-1}\le1$.

La forme linéaire de coefficients $w_i=D\,\mathrm{sgn}(a_i)|a_i|^{p-1}$ a donc $\|w\|_\infty\le1$ et $\|w\|_{p'}=D$, où $p'=p/(p-1)$. Pour toute décomposition $a=b+c$, l’inégalité de Hölder donne $D=\langle w,a\rangle\le\|b\|_1+D\|c\|_p$. La décomposition $b=0$ donne l’inégalité opposée. Ainsi $\|a\|_D=D$, ce qui force la constante des témoins à être au moins $D$.

Pour un exposant $p$ fixé, on peut prendre $D$ arbitrairement grand. Chaque $X_D$ est néanmoins isomorphe au même espace $\ell_p\oplus_\infty\ell_r$. L’exemple exclut une constante commune à toutes ces normes équivalentes. La question de fermeture concerne une norme fixée sur un seul espace. Cet exemple la laisse ouverte.
