# Loi limite de l'ouverture visible d'un arbre

3 décembre 2026. Annexe mathématique au travail sur le verger de Poisson. La géométrie, le transfert au modèle limite et les atomes sont démontrés ici sur papier. Le passage analytique de l'identité des excès (2) à la fonction de survie (1) a été vérifié en Lean. Aucun envoi externe de cette annexe ; sa priorité bibliographique n'est pas établie.

Pour un arbre observé dans une direction strictement intérieure au quadrant, à la distance critique \(R=t/(dr)\), l'ouverture visible normalisée converge vers une variable \(L\in[0,2]\) dont la loi est

\[
\boxed{\mathbb P(L>\ell)=
\left(1+t-\frac{t\ell}{2}\right)e^{-2t-t\ell/2},
\qquad 0\le\ell<2.}
\tag{1}
\]

Conditionnellement à la visibilité, son espérance vaut \(2/(1+t)\). Sur un axe du quadrant, la loi conditionnelle correspondante est une exponentielle de paramètre \(t/2\), tronquée à 2. Il s'agit de l'ouverture apparente projetée, et non de la longueur d'un arc mesuré sur la circonférence du tronc.

## Modèle et normalisation

Les centres des autres arbres forment un processus de Poisson d'intensité \(d>0\) dans le quadrant ; tous les disques ont rayon \(r\). On ajoute un arbre cible déterministe, indépendamment de ce processus. C'est le point de vue utilisé pour calculer la visibilité d'un arbre par la formule de Mecke. Le segment de vue ne doit entrer dans aucun disque ouvert, celui de la cible compris.

Après division des distances par \(r\), le rayon vaut 1 et l'intensité est \(\lambda=dr^2\). Fixons \(t>0\), et plaçons la cible à distance \(s=t/\lambda\). Dans le repère orienté vers son centre, un rayon faisant l'angle \(\varphi\) avec l'axe est repéré par

\[
w=s\tan\varphi.
\]

La cible occupe l'intervalle de directions \([-a_\lambda,a_\lambda]\), où
\(a_\lambda=s/\sqrt{s^2-1}\to1\). Notons \(L_\lambda\) la mesure de l'ensemble des \(w\) visibles, et \(K_\lambda\) son nombre de composantes connexes. Les événements de tangence dégénérée ont probabilité nulle. L'angle central du tronc est fixé dans \((0,\pi/2)\) pour la limite intérieure.

## Le modèle limite intérieur

Étirons les coordonnées longitudinales et conservons les transversales : \((X,Y)=(\lambda u,v)\). Le processus a maintenant intensité 1. Pour un angle strictement intérieur, sa restriction pertinente converge vers un processus de Poisson sur \((0,t)\times\mathbb R\).

Un centre \((X,Y)\), avec \(0<X<t\), cache l'intervalle

\[
\left(\frac{t(Y-1)}X,\frac{t(Y+1)}X\right)
\]

de la cible \([-1,1]\). Sa longueur \(2t/X\) est strictement supérieure à 2. Une telle ombre ne peut donc enlever un intervalle strictement intérieur à la cible : elle en retire un préfixe, un suffixe ou la totalité. L'ensemble visible limite est vide ou constitue un seul intervalle.

Pour \([a,a+\ell]\subset[-1,1]\), l'ensemble des centres qui bloquent au moins un de ses rayons a, à l'abscisse \(X\), une tranche de longueur \(2+X\ell/t\). Son aire est

\[
\int_0^t\left(2+\frac{X\ell}t\right)dX=2t+\frac{t\ell}2.
\]

La probabilité que tout ce segment de directions soit libre est donc \(e^{-2t-t\ell/2}\), indépendamment de \(a\).

Comme l'ensemble visible est un intervalle de longueur \(L\), la mesure des points de départ \(a\) pour lesquels \([a,a+\ell]\) reste visible est \((L-\ell)_+\). Tonelli donne

\[
\mathbb E[(L-\ell)_+]=(2-\ell)e^{-2t-t\ell/2},
\qquad 0\le\ell\le2.
\tag{2}
\]

La dérivée à droite de \(\mathbb E[(L-\ell)_+]\) est \(-\mathbb P(L>\ell)\) : le quotient de différences est borné par 1, ce qui justifie la dérivation sous l'espérance. La dérivée de (2) prouve (1).

Ce dernier passage est formalisé dans `OrchardLongueur.lean` : `VergerLongueur.derivee_droite` établit la dérivée de l'excès pour toute variable réelle intégrable sous une mesure finie ; `calcul` dérive le membre de droite de (2) ; `loi_interieure` en déduit (1), pour \(0\le\ell<2\), en supposant (2). Le dernier audit du noyau est accepté, sans avertissement, avec uniquement `propext`, `Classical.choice` et `Quot.sound` (41,56 s). Le code source et son journal accompagnent l'archive de reproduction. Cette validation ne formalise ni le calcul géométrique de (2), ni le couplage des disques, ni les atomes ci-dessous.

La loi possède deux atomes :

\[
\mathbb P(L=0)=1-(1+t)e^{-2t},\qquad
\mathbb P(L=2)=e^{-3t}.
\]

Sur \((0,2)\), sa densité est

\[
f_L(\ell)=\frac t2\left(2+t-\frac{t\ell}2\right)e^{-2t-t\ell/2}.
\]

Deux vérifications immédiates sont

\[
\mathbb E L=2e^{-2t},\qquad
\mathbb E[L\mid L>0]=\frac2{1+t}.
\]

La première s'obtient aussi en intégrant sur la cible la probabilité \(e^{-2t}\) de visibilité d'un rayon fixé. La probabilité que l'ouverture limite soit entière, conditionnellement à la visibilité, vaut \(e^{-t}/(1+t)\).

## Retour aux disques : longueur et nombre de composantes

Une convergence des longueurs ne suffit pas à contrôler le nombre de composantes : des intervalles de longueur tendant vers zéro pourraient subsister. Voici un contrôle géométrique séparé.

Tout centre susceptible de bloquer un segment menant à la cible appartient, dans les coordonnées \((X,Y)\), au rectangle

\[
[-\lambda,t+2\lambda]\times[-2,2].
\]

En effet, le point de contact avec le tronc a des coordonnées longitudinales entre \(s-1\) et \(s+1\), et une coordonnée transversale entre \(-1\) et 1. Un disque qui rencontre le segment vers ce point a son centre à distance au plus 1 de ce segment.

Supposons \(s>4\) et retirons les deux bandes

\[
B_0=[-\lambda,2\lambda]\times[-2,2],\qquad
B_t=[t-2\lambda,t+2\lambda]\times[-2,2].
\]

Tout bloqueur restant a une coordonnée longitudinale \(2<u<s-2\), et \(|v|\le2\). Il est entièrement devant la cible, et

\[
\|(u,v)\|^2<(s-2)^2+4<s^2.
\]

Son ombre angulaire a donc longueur supérieure à \(2\arcsin(1/s)\), l'ouverture totale de la cible. Chacune de ces ombres retire seulement un préfixe ou un suffixe. En l'absence de centre dans \(B_0\cup B_t\), l'ensemble visible est ainsi connexe ou vide.

L'aire totale des bandes est au plus \(28\lambda\). Le processus transformé est de densité 1 sur un sous-ensemble du plan, même près des axes. Par conséquent,

\[
\boxed{\mathbb P(K_\lambda\ge2)
\le1-e^{-28\lambda}\le28\lambda.}
\tag{3}
\]

Cette borne est uniforme en l'angle. Elle n'affirme pas que plusieurs composantes apparaissent effectivement ; elle suffit à les exclure dans la limite.

Pour la convergence de la longueur, on peut coupler tous les petits \(\lambda\) à un même processus d'intensité 1. Les centres pertinents restent dans un rectangle fixe borné. Il contient presque sûrement un nombre fini de centres, sans centre sur \(X=0\) ni \(X=t\). Pour un angle strictement intérieur, les centres retenus sont finalement exactement ceux dont \(0<X<t\). Les extrémités de leurs ombres convergent vers \(t(Y\pm1)/X\), tandis que \(a_\lambda\to1\). Les extrémités limites sont presque sûrement distinctes et ne coïncident pas avec \(\pm1\). Ces faits donnent \(L_\lambda\to L\) presque sûrement dans ce couplage, puis en loi et en moyenne, car \(L_\lambda\) est uniformément bornée pour \(s>4\).

La convergence de la visibilité et (3) donnent séparément

\[
\begin{aligned}
\mathbb P(K_\lambda=0)&\longrightarrow1-(1+t)e^{-2t},\\
\mathbb P(K_\lambda=1)&\longrightarrow(1+t)e^{-2t},\\
\mathbb P(K_\lambda=k)&\longrightarrow0\quad(k\ge2).
\end{aligned}
\]

Ce sont des résultats pour un arbre cible à l'échelle fixée \(t\), pas une loi jointe pour tous les arbres du verger.

## Loi de la couche près d'un axe

Plaçons maintenant la cible normalisée en \((t/\lambda,z)\), avec \(z\ge0\) fixé. Cela décrit la couche où l'angle est de l'ordre de \(\lambda\). Le processus limite est restreint à \(0<X<t,\ Y\ge0\), et la cible devient \([z-1,z+1]\). Notons \(L_z\) sa longueur visible.

Définissons, pour \(a\ge-1\),

\[
g(a)=\begin{cases}1+a/2,&-1\le a\le1,\\
2-1/(2a),&a\ge1.\end{cases}
\]

Pour un segment \([a,a+\ell]\) de cette cible, la tranche des bloqueurs est
\([aX/t-1,(a+\ell)X/t+1]\cap[0,\infty)\). Son aire totale vaut \(t(g(a)+\ell/2)\). La même identité de Tonelli donne

\[
\mathbb E[(L_z-\ell)_+]
=e^{-t\ell/2}\int_{z-1}^{z+1-\ell}e^{-tg(a)}\,da.
\]

Donc, pour \(0\le\ell<2\),

\[
\boxed{\mathbb P(L_z>\ell)=e^{-t\ell/2}
\left[e^{-tg(z+1-\ell)}+
\frac t2\int_{z-1}^{z+1-\ell}e^{-tg(a)}\,da\right].}
\tag{4}
\]

L'atome en 2 vaut \(e^{-t(g(z-1)+1)}\). Pour \(\ell=0\), une intégration par parties ramène (4) à la probabilité de visibilité de la couche déjà obtenue dans le calcul du terme constant du verger. Quand \(z\to\infty\), \(g\to2\) et (4) redonne la loi intérieure (1).

Sur l'axe, \(z=0\), la formule se simplifie en

\[
\mathbb P(L_0>\ell)=e^{-t(1+\ell)/2},\qquad0\le\ell<2.
\]

Ainsi \(\mathbb P(L_0>0)=e^{-t/2}\), et conditionnellement à cet événement,

\[
L_0\ \overset{\rm loi}=\ \min(E,2),\qquad E\sim\operatorname{Exp}(t/2).
\]

Son espérance conditionnelle est \(2(1-e^{-t})/t\), et son atome conditionnel en 2 vaut \(e^{-t}\). La convergence géométrique se justifie par le même couplage fini, cette fois dans le demi-plan \(Y\ge0\). La borne (3) continue de contrôler les composantes évanescentes.

## Provenance et limites de nouveauté

Les calculs de vide et de couverture d'intervalles appartiennent à une littérature ancienne ; Stadje étudie notamment les distributions de composantes de modèles de couverture par intervalles. Hedegaard donne déjà, pour le verger du plan, les distributions des angles de blocage gauche et droite ainsi que l'espérance du nombre d'arbres visibles. La loi intérieure ci-dessus peut être reliée à ces formules. La recherche effectuée ne permet pas de revendiquer une nouveauté bibliographique, notamment pour la loi de couche (4). [Stadje, 1989](https://doi.org/10.1137/0149093) · [Hedegaard, juin 2019, §2.1, p. 9–12 imprimées](https://kurser.math.su.se/pluginfile.php/20130/mod_folder/content/0/Kandidat/2019/2019_14_report.pdf?forcedownload=1)

Le modèle limite intérieur, la loi de couche et la borne de disparition des composantes multiples ont été relus indépendamment. Les lois affichées sont des conséquences mathématiques du modèle précis exposé ici. Elles ne décrivent ni des arbres de rayons variables, ni les écarts entre arbres distincts, ni une configuration forestière réelle.

## Contrôle numérique reproductible — 3 décembre 2026

Le programme tire directement les centres du processus de Poisson dans un rectangle contenant tous les bloqueurs pertinents, construit leurs ombres puis calcule leur union. Il ne tire pas les longueurs depuis la loi annoncée. Six configurations et leurs graines ont été fixées avant le calcul ; chacune comporte 100 000 réalisations. Les trois statistiques contrôlées sont la probabilité d'une ouverture non vide, celle d'une ouverture entière et la longueur moyenne.

Chaque cellule présente **simulation / formule**.

| Configuration | Ouverture non vide | Ouverture entière | Longueur moyenne |
|---|---:|---:|---:|
| Intérieur, t = 0,4 | 0,62830 / 0,62906 | 0,29930 / 0,30119 | 0,89509 / 0,89866 |
| Intérieur, t = 1,5 | 0,12350 / 0,12447 | 0,01122 / 0,01111 | 0,09920 / 0,09957 |
| Intérieur, t = 3 | 0,00962 / 0,00992 | 0,00012 / 0,00012 | 0,00499 / 0,00496 |
| Axe, t = 0,7, z = 0 | 0,70748 / 0,70469 | 0,35082 / 0,34994 | 1,01759 / 1,01357 |
| Couche, t = 1,6, z = 0,8 | 0,25578 / 0,25698 | 0,04935 / 0,04783 | 0,24353 / 0,24176 |
| Couche, t = 0,45, z = 3 | 0,62772 / 0,62791 | 0,28909 / 0,29011 | 0,87552 / 0,87919 |

Pour les 18 comparaisons simultanées, l'inégalité de Hoeffding et une union de bornes donnent, sous des tirages indépendants idéaux, un risque global d'au plus 1 %. Le rayon fixé est

\[
h=\sqrt{\frac{\log(2\times18/0{,}01)}{2\times100000}}
\simeq0{,}006399
\]

pour les probabilités, et \(2h\simeq0{,}012798\) pour la longueur dans \([0,2]\). **Les 18 écarts respectent ces tolérances.** Le JSON conserve aussi les erreurs types estimées et les effectifs bruts. La quadrature des formules de couche possède une borne analytique d'erreur de troncature inférieure à \(5\times10^{-15}\) pour ces paramètres ; les arrondis flottants ne sont pas certifiés par arithmétique d'intervalles.

Le cas t = 3 ne comporte que 12 ouvertures entières observées : le contrôle absolu est compatible avec la formule, mais peu précis relativement pour cet événement rare. Les 600 000 configurations respectent également la connexité attendue du modèle limite. Cela ne constitue ni une preuve mathématique supplémentaire ni une simulation du modèle initial à rayon fini.

Reproduction depuis la racine du dossier, avec Python standard uniquement :

```text
python -X utf8 work/pistes-supplementaires/dec03/orchard-opening-monte-carlo.py
```

Les graines, résultats détaillés, version de Python et SHA-256 du programme figurent dans `work/pistes-supplementaires/dec03/orchard-opening-monte-carlo.json`. Le contrôle est distinct du raisonnement de transfert géométrique établi plus haut.

## Contrôle séparé avec les disques à rayon fini

Un second programme simule des disques de rayon 1, d'intensité \(\lambda\), avec une cible à distance \(s=t/\lambda\). Les centres sont tirés dans \([-1,s+2]\times[-2,2]\), puis restreints au quadrant dans les coordonnées physiques. Ce rectangle contient tous les centres capables de bloquer la cible. Aucun maillage angulaire n'est utilisé : les tangentes aux disques et les directions des intersections de leurs cercles découpent les intervalles où l'ordre des premiers contacts reste constant. L'intersection de deux disques peut ainsi modifier l'ombre réelle, contrairement à un simple modèle de bandes infinies.

Pour chaque direction, le premier contact avec la cible est comparé à celui du bloqueur. Les intervalles obtenus sont réunis et leur complément est mesuré dans la coordonnée projetée \(w=s\tan\varphi\). Ce calcul a passé **15 000 comparaisons aléatoires** avec un second test géométrique : distance du centre bloqueur au segment fermé allant de l'origine au premier contact cible. La géométrie reste calculée en nombres flottants, sans certificat d'arrondi.

Six configurations de 60 000 réalisations, avec graines fixées, comparent un angle intérieur \(\theta=\pi/4\), à \(t=1\), et l'axe \(\theta=0\), à \(t=0{,}7\). Les chiffres ci-dessous sont les estimations à rayon fini ; les dernières lignes donnent leurs limites théoriques.

| Régime | λ | Ouverture non vide | Ouverture entière | Longueur projetée moyenne |
|---|---:|---:|---:|---:|
| Intérieur, t = 1 | 0,12 | 0,30592 | 0,04020 | 0,31297 |
| Intérieur, t = 1 | 0,03 | 0,27927 | 0,04657 | 0,27939 |
| Intérieur, t = 1 | 0,0075 | 0,26873 | 0,04817 | 0,26708 |
| Limite intérieure | 0 | 0,27067 | 0,04979 | 0,27067 |
| Axe, t = 0,7 | 0,12 | 0,69878 | 0,29663 | 1,03079 |
| Axe, t = 0,7 | 0,03 | 0,70513 | 0,33360 | 1,01619 |
| Axe, t = 0,7 | 0,0075 | 0,70503 | 0,34638 | 1,01464 |
| Limite sur l'axe | 0 | 0,70469 | 0,34994 | 1,01357 |

Pour les 18 estimations, le même contrôle de Hoeffding simultané à 99 % donne un rayon de **0,008261** pour les probabilités. Pour la longueur, bornée par \(2a_\lambda\), le rayon varie de **0,016522 à 0,016770**. Ces intervalles encadrent les espérances **à λ fixé** : ils ne supposent pas que celles-ci soient déjà égales à leurs limites.

À λ = 0,12, plusieurs différences sont clairement détectées, notamment la probabilité d'ouverture entière sur l'axe. À λ = 0,0075, les six statistiques sont compatibles avec les limites dans ces intervalles. Cette expérience soutient le transfert géométrique annoncé, mais trois valeurs de λ ne prouvent ni sa convergence ni sa vitesse. Aucune composante multiple n'a été observée ; cette absence finie ne remplace pas la borne théorique (3).

Reproduction :

```text
python -X utf8 work/pistes-supplementaires/dec03/orchard-finite-disks-monte-carlo.py
```

Résultats complets, graines, incertitudes et SHA-256 : `work/pistes-supplementaires/dec03/orchard-finite-disks-monte-carlo.json`. Le programme, son journal et le code Lean `OrchardLongueur.lean` sont destinés à la même archive de reproduction.
