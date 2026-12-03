# Le terme constant du nombre d’arbres visibles dans le quadrant

3 décembre 2026. Pour l’espérance du nombre d’arbres visibles depuis l’origine dans un quadrant de Poisson d’intensité $d$, avec des disques de rayon $r$, on obtient le développement à trois termes

$$
\mathbb E V_Q(r)=\frac{\pi}{4dr^2}
 +\frac12\log\frac1{dr^2}
 +\frac72\log3+\frac12\log2-\frac52-\frac{\gamma}{2}+o(1).
$$

Ici $d>0$ est fixé, $r$ tend vers zéro et $\gamma$ désigne la constante d’Euler. Le terme constant vaut environ 1,403. Le calcul affine le résultat principal de la première note. Il porte sur Q1 dans le modèle de Poisson ; sa justification est une démonstration mathématique sur papier, relue indépendamment au sein de la session. [Définitions, résultat principal et preuves Lean disponibles](2026-12-03-MO-334845-verger.md) · [Question de Joseph O’Rourke, constante proposée par fedja et calcul heuristique d’Anders Kaseorg](https://mathoverflow.net/questions/334845/visibility-in-a-growing-orchard)

## Comparaison à deux échelles

On reprend la notation de la première note. Après changement d’échelle, les disques ont rayon 1 et l’intensité est $\lambda=dr^2$. Un arbre est inséré à distance $s=t/\lambda$ et à angle $\theta$. Sa probabilité de visibilité est $p_Q(s,\theta)$ dans le quadrant et $p_F(s)$ dans le plan entier. On note $\Delta=p_Q-p_F$, $\theta_0=\pi/4$ et $p(t)=(1+t)e^{-2t}$. La symétrie et la formule de Mecke donnent

$$
\mathbb E V_Q-\mathbb E V_F/4
 =2\int_0^\infty t\int_0^{\theta_0}\Delta/\lambda\,d\theta\,dt .
$$

Pour $0<\lambda\le1/2$, les deux probabilités sont majorées par $C e^{-t/18}$, avec $C$ absolue. Pour $s>1$, l’arbre sous-tend un demi-angle $\alpha=\arcsin(1/s)$. Deux ensembles de centres extérieurs encadrent la perte de visibilité. Un centre de $D^-$ bloque tous les rayons qui atteignent cet arbre, un centre de $D^+$ en bloque au moins un. Par indépendance, $p_Q(1-e^{-\lambda|D^-|})\le\Delta\le p_Q(1-e^{-\lambda|D^+|})$.

Posons $\delta=16\lambda(1+1/t)$. Lorsque $\delta\le\theta\le\theta_0$, on a $s\theta\ge16(1+t)$, donc $\alpha\le2/s\le\theta/8$. Pour un centre extérieur $(x,-h)$ avec $x,h\ge0$, la distance à la droite d’angle $\varphi\in[\theta-\alpha,\theta+\alpha]$ vaut $x\sin\varphi+h\cos\varphi$. Le triangle

$$
x\sin(\theta-\alpha)+h\cos(\theta+\alpha)\le1
$$

contient la partie de $D^+$ dans ce quadrant. Le triangle défini par $x\sin(\theta+\alpha)+h\cos(\theta-\alpha)<1$, privé de $x<3$, est contenu dans $D^-$. En effet, la projection $x\cos\varphi-h\sin\varphi$ est positive puisque $h\le\sqrt2$ et $\varphi\le9\pi/32$. Elle est au plus $x\le\pi/(2\theta)<s-1$, donc se situe avant le premier contact avec l’arbre. Le retrait de $x<3$ coûte une aire bornée. La partie de $D^+$ dans $x<0$ a aussi une aire bornée par le tube du segment central. L’aire de chacun de ces deux triangles est $1/(2\sin(\theta\pm\alpha)\cos(\theta\mp\alpha))$. Par le théorème des accroissements finis, les deux aires valent $1/(2\theta)+O(1+1/(s\theta^2))$ uniformément.

En développant les exponentielles avec erreur quadratique et en utilisant $\Delta\le C p_Q\lambda/\theta$ pour remplacer $p_Q$ par $p_F$ dans le premier terme, on trouve

$$
\left|\Delta/\lambda-p_F/(2\theta)\right|
 \le C e^{-t/18}\left(1+\frac{\lambda+1/s}{\theta^2}\right)
 \qquad(\delta\le\theta\le\theta_0). \tag{1}
$$

Pour $\theta<\delta$, utiliser $\Delta\le p_Q$. Il s’ensuit sur tout l’intervalle angulaire que

$$
\int_0^{\theta_0}\left|\Delta/\lambda-
 \frac{p_F}{2\theta}\mathbf1_{s\theta\ge1}\right|d\theta
 \le C e^{-t/18}\bigl(1+1/t+\log(1+t)\bigr). \tag{2}
$$

En effet, l’intervalle initial a longueur au plus $\delta$ et le terme soustrait y intervient seulement entre $1/s$ et $\delta$, avec $s\delta=16(1+t)$. Dans la partie restante, l’intégrale du second terme de (1) est bornée puisque $(\lambda+1/s)/\delta=1/16$. Cette démonstration couvre aussi $\delta>\theta_0$. Multipliée par $t$, la borne (2) est intégrable.

## Loin des axes

Pour $t>0$ et $0<\theta\le\theta_0$ fixés, les segments de premier contact convergent vers la demi-droite centrale. Pour tout centre fixe, sa distance aux segments converge uniformément sur les directions de visée vers sa distance à cette demi-droite. Les positions extérieures possibles sont dans un même ensemble borné par l’estimation de tube. Hors la frontière de mesure nulle du tube unité, les indicatrices de $D^-$ et $D^+$ ont donc la même limite. La probabilité $p_Q$ tend vers $p(t)$ par le calcul radial de la première note. On en déduit $\Delta/\lambda\to p(t)A_\theta$, où $A_\theta$ est l’aire du tube unité de la demi-droite située hors du quadrant.

Le demi-disque arrière est tout entier extérieur et a pour aire $\pi/2$. Dans le ruban avant de coordonnées $(u,w)$ avec $u\ge0$ et $|w|\le1$, la longueur extérieure vaut $(-w)\cot\theta$ pour $w<0$ et $w\tan\theta$ pour $w>0$. Ainsi

$$
A_\theta=\frac{\pi}{2}+\frac{\cot\theta+\tan\theta}{2}.
$$

## À distance angulaire de l’ordre de $1/s$ d’un axe

Fixons $z=s\theta\ge0$ et $t>0$. Représentons les centres par $(X,Y)=(\lambda x,y)$. Dans ces coordonnées leur processus est de Poisson d’intensité 1 sur le quadrant, indépendamment de $\lambda$. Le disque de l’arbre inséré s’aplatit vers le segment $X=t$, $Y\in[z-1,z+1]$. Étiquetons un rayon par sa hauteur $w$ en $X=t$.

Presque sûrement la visibilité converge vers celle de la configuration suivante. L’intervalle à voir est $[z-1,z+1]$. Chaque centre $(X,Y)$ tel que $0<X<t$ cache les $w$ vérifiant $|Xw/t-Y|<1$. Pour justifier la convergence, utilisons le même processus pour toutes les intensités dans les coordonnées transformées. Les centres pertinents sont tous dans un rectangle borné dépendant de $t,z$, car chaque rayon de visée reste à hauteur bornée avant d’arriver à la cible. Presque sûrement, les centres dans ce rectangle sont en nombre fini et aucun n’est sur $X=0$ ou $X=t$. Pour chacun, les deux tangentes convergent en hauteur vers $t(Y\pm1)/X$, comme on le voit à partir de la distance à une droite de pente $\lambda w/t$. Pour $X<t$ le contact est en avant de la cible. Pour $X>t$ le disque ne peut l’occulter dès que $\lambda$ est assez petit. Les extrémités d’ombres limites sont distinctes et différentes de $z\pm1$ presque sûrement par continuité des coordonnées. La couverture d’un intervalle est alors stable par petite perturbation de ces extrémités. Le modèle autorise un point de contact sous l’axe si le disque inséré y déborde.

Pour $w\ge-1$, l’aire des positions qui bloquent la hauteur $w$ est la somme, pour $0<X<t$, des longueurs de $[Xw/t-1,Xw/t+1]\cap[0,\infty)$. Elle vaut $t g(w)$ avec

$$
g(w)=
\begin{cases}
1+w/2,&-1\le w\le1,\\
2-1/(2w),&w\ge1 .
\end{cases}
$$

Toutes les ombres ont largeur $2t/X\ge2$. L’indicateur de visibilité est donc la somme de l’indicateur de l’extrémité gauche découverte et du nombre d’extrémités droites découvertes dans l’intervalle. La densité d’extrémités droites vaut $\frac t2(1-w^{-2})$ pour $w\ge1$ et zéro pour $w<1$, par le changement de variable $Y=Xw/t-1$. La formule de Mecke donne la probabilité limite

$$
q(t,z)=e^{-t g(z-1)}
 +\frac t2\int_{\max(1,z-1)}^{z+1}(1-w^{-2})e^{-t g(w)}\,dw . \tag{3}
$$

En particulier sur l’axe cette probabilité vaut $e^{-t/2}$. La forme du terme constant dépend de ce régime, qui échappe à la limite prise à angle fixe.

## Intégration et constante

Pour le reste obtenu après soustraction de $p_F\mathbf1_{s\theta\ge1}/(2\theta)$, fixons d’abord $t>0$. Sur $[0,M/s]$, le changement $z=s\theta$ et (3) donnent la limite par convergence dominée, pour chaque $M$ fixé. Sur $[\eta,\theta_0]$, on utilise la limite à angle fixe. Sur l’intervalle intermédiaire, (1) majore l’intégrale en valeur absolue par $C e^{-t/18}(\eta+(1+t)/M)$ dès $M\ge16(1+t)$. On peut donc faire tendre $\eta$ vers zéro et $M$ vers l’infini, puis intégrer en $t$ grâce à (2).

La quantité retirée contribue exactement $\int_0^\infty t p_F(t/\lambda)\max(0,\log(t\theta_0/\lambda))dt$. Y remplacer la partie positive par le logarithme coûte $O(\lambda^2)$ par intégration sur $0<t<\lambda/\theta_0$. Par la formule de Mecke dans le plan entier et le résultat exact d’Hedegaard,

$$
\int_0^\infty t p_F(t/\lambda)dt
 =\lambda\mathbb EV_F/(2\pi)
 = e^{-\pi\lambda}\bigl(1/2+\pi\lambda/4\bigr).
$$

Le coefficient de $\log(1/\lambda)$ peut donc être remplacé par $1/2$ avec une erreur qui tend vers zéro. Le terme en $\log(\theta_0t)$ converge par domination exponentielle. Le reste à angle fixe vaut

$$
2\int_0^\infty t p(t)dt\int_0^{\theta_0}\!\left(A_\theta-\frac1{2\theta}\right)d\theta
=\frac{\pi^2}{8}-\frac12\log\theta_0.
$$

Le logarithme de $\theta_0$ s’annule avec celui de la quantité retirée. Le terme $\pi^2/8$ s’annule avec la constante $-\pi^2/8$ dans le développement de $\mathbb EV_F/4$. Il reste

$$
C=2J+\int_0^\infty t p(t)\log t\,dt,\qquad
J=\int_0^\infty\!\int_0^\infty\left[q(t,z)-p(t)
-\mathbf1_{z\ge1}\frac{t p(t)}{2z}\right]dt\,dz .
$$

Cette intégrale est absolument convergente. Pour $z\ge16(1+t)$, (1) avec $\theta=z/s$, après multiplication par $\lambda$ et passage à la limite, majore l’intégrande en valeur absolue par $C e^{-t/18}t(1+t)/z^2$. En dessous, la probabilité est majorée par $Ce^{-t/18}$ et le terme soustrait supplémentaire par $t p(t)\mathbf1_{z\ge1}/(2z)$. Les deux régions donnent des intégrales finies. On peut donc intégrer (3) en $t$ à $z$ fixé, puis intégrer en $z$ jusqu’à $U$ et faire tendre $U$ vers l’infini.

Posons $f(w)=(1-w^{-2})/g(w)^2$ pour $w\ge1$. L’intégrale des extrémités exposées jusqu’à $z=U>2$ est $\int_1^{U-1}f(w)dw+\frac12\int_{U-1}^{U+1}(U+1-w)f(w)dw$. Sa différence avec $\int_1^U f$ tend vers zéro car $f(w)\to1/4$. Comme $\int p(t)dt=3/4$ et $\int t p(t)dt=1/2$, il vient

$$
J=\lim_{U\to\infty}\left[
\int_0^U\frac{dz}{g(z-1)}+\int_1^U f(w)dw-\frac34U-\frac14\log U\right].
$$

La première intégrale vaut $2\log3+(U-2)/2+\log((4U-5)/3)/8$. Pour la deuxième, une primitive est $w/4+\log(4w-1)/8+15/(16(4w-1))$. Cela donne $J=(7/4)\log3+(1/2)\log2-25/16$. Enfin, la dérivée de l’intégrale gamma aux entiers 2 et 3 donne $\int_0^\infty t p(t)\log t\,dt=5/8-(\gamma+\log2)/2$. On obtient la constante annoncée. [Hedegaard, espérance exacte dans le plan entier, équation 21](https://kurser.math.su.se/pluginfile.php/20130/mod_folder/content/0/Kandidat/2019/2019_14_report.pdf?forcedownload=1)
