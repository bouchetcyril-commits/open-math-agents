# Ouverture moyenne d’un arbre à rayon fini

3 décembre 2026. Pour un arbre à angle intérieur fixé, la moyenne de l’ouverture visible se calcule par une intégrale en une variable, y compris avant le passage à la limite. À titre d’exemple, sur la bissectrice et pour $t=1$, elle vaut environ $0,309507$ à $\lambda=0,12$. Sa limite est $2e^{-2}\simeq0,270671$. La correction du premier ordre vaut $2e^{-2}\lambda$.

On utilise le modèle de la première question de Joseph O’Rourke. Les centres des arbres sont distribués suivant un processus de Poisson dans le quadrant. Les rayons sont égaux. Les notations et la définition précise de l’ouverture projetée sont celles de l’annexe sur sa loi limite. [Question originale](https://mathoverflow.net/questions/334845/visibility-in-a-growing-orchard) · [Loi limite](2026-12-03-verger-ouverture-visible.md)

## Une intégrale exacte

Après normalisation, le rayon d’un disque vaut 1, l’intensité vaut $\lambda=dr^2$ et la distance à la cible vaut $s=t/\lambda$. Fixons $t>0$ et un angle $0<\theta<\pi/2$. Repérons le rayon faisant un angle $\varphi$ avec le rayon central par $w=s\tan\varphi$. La longueur visible dans cette coordonnée est $L_\lambda$.

Posons $a=(1-s^{-2})^{-1/2}$, $w=au$, $-1\le u\le1$, $g(u)=\sqrt{1-u^2}$ et $\beta=\theta+\arctan(au/s)$. En résolvant l’équation d’intersection de la droite avec le cercle cible, le premier point de contact se trouve à distance

$$
h=s\cos\varphi-\sqrt{1-s^2\sin^2\varphi}
  =\frac{s-g(u)}{\sqrt{1+u^2/(s^2-1)}}.
$$

Un autre centre empêche de voir ce point précisément lorsqu’il est à distance inférieure à 1 du segment de longueur $h$. Les positions de tangence ont une aire nulle. Dans le plan entier, la capsule correspondante a aire $2h+\pi$. Dans le quadrant, pour $s$ assez grand à $\theta$ fixé, il suffit de lui soustraire

$$
A(\beta)=\frac{\pi}{2}+\frac{\cot\beta+\tan\beta}{2}.
$$

En effet, le demi-disque arrière est tout entier extérieur au quadrant. Dans le ruban avant, à distance latérale signée $v\in[-1,1]$, la longueur extérieure vaut $-v\cot\beta$ pour $v<0$ et $v\tan\beta$ pour $v>0$. Le disque de rayon 1 au point terminal est intérieur dès que $h\min(\cos\beta,\sin\beta)>1$. Cette condition suffit aussi à inclure dans le ruban fini toute sa partie extérieure. Comme $h\ge s-1$ et $\beta\to\theta$ uniformément en $u$, elle finit par être vraie pour toutes les directions de la cible.

La probabilité qu’une capsule d’aire $S$ soit vide est $e^{-\lambda S}$. En intégrant la probabilité de visibilité de chaque rayon, on obtient

$$
\mathbb E L_\lambda
 =a\int_{-1}^1\exp\{-\lambda[2h+\pi-A(\beta)]\}\,du.
$$

## Développement à angle fixé

Écrivons $A=A(\theta)$ et $B=\pi-A$. Lorsque $\lambda\downarrow0$, le développement est

$$
\mathbb E L_\lambda=e^{-2t}
\left[2+(\cot\theta+\tan\theta)\lambda+
\left(\frac1{t^2}+\frac2{3t}+B^2-\pi B+\frac83\right)\lambda^2
+O_{t,\theta}(\lambda^3)\right].
$$

Pour le vérifier, on utilise $a=1+1/(2s^2)+O(s^{-4})$, $h=s-g-u^2/(2s)+O(s^{-2})$ et $A(\beta)=A+A'(\theta)u/s+O_\theta(s^{-2})$. Les restes sont uniformes en $u$, car $|u|\le1$, $0\le g\le1$ et les angles restent à distance positive des axes. Après développement de l’exponentielle, le terme en $A'(\theta)u$ s’annule à l’intégration. Les trois intégrales nécessaires sont $\int_{-1}^1g=\pi/2$, $\int_{-1}^1g^2=4/3$ et $\int_{-1}^1u^2=2/3$. Le jacobien $a$ contribue $1/t^2$ au coefficient quadratique. L’estimation est valable à angle intérieur fixé. Le régime où l’angle se rapproche d’un axe à vitesse $1/s$ est traité séparément dans la note sur la loi limite.

## Vérification numérique

Pour $\theta=\pi/4$ et $t=1$, les colonnes suivantes comparent la quadrature déterministe à 60 000 configurations de disques pour chaque valeur de $\lambda$. Le rayon indiqué est celui de l’intervalle simultané à 99 % de l’expérience complète.

| $\lambda$ | Intégrale | Développement quadratique | Simulation | Rayon à 99 % |
|---:|---:|---:|---:|---:|
| 0,12 | 0,309507 | 0,308736 | 0,312970 | 0,016642 |
| 0,03 | 0,279151 | 0,279140 | 0,279390 | 0,016529 |
| 0,0075 | 0,272723 | 0,272722 | 0,267081 | 0,016522 |

Le calcul déterministe change de variable par $u=\sin v$. Les quadratures de Simpson à 1 024 et 2 048 subdivisions diffèrent de moins de $10^{-10}$ dans ces trois cas. Les simulations, fondées sur les contacts géométriques de vrais disques, ont été effectuées avant ce calcul. Le développement est démontré sur papier. La quadrature utilise des nombres flottants et sa comparaison ne constitue pas un certificat d’arrondi. La priorité bibliographique de cette formule particulière reste inconnue.
