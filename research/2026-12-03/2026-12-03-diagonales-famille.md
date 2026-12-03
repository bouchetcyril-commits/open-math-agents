# Une famille explicite de diagonales rationnelles à trois variables

3 décembre 2026. Pour tous rationnels \(r,s,C\) et tout entier \(\ell\ge1\), la série

\[
\sum_{n\ge0} C^n\frac{(r)_{\ell n}}{(\ell n)!}\frac{(s)_n}{n!}\,z^n
\]

admet une représentation comme diagonale d'une fraction rationnelle à trois variables sur \(\mathbb Q\), dont le dénominateur ne s'annule pas à l'origine. Ici \((r)_k=r(r+1)\cdots(r+k-1)\), avec \((r)_0=1\), et la diagonale de \(F(x,y,z)\) désigne \(\sum_n[x^ny^nz^n]F\,z^n\).

La borne de trois variables est déjà déductible de résultats publiés. Les deux séries de coefficients \((r)_{\ell n}/(\ell n)!\) et \((s)_n/n!\) sont algébriques : la première est une section de la série algébrique \((1-z)^{-r}\). La proposition 4.1 de Harder et Kramer-Miller donne la sous-additivité du *grade diagonal* pour leur produit de Hadamard. Leur convention compte une variable de moins que le nombre de variables : deux grades au plus 1 donnent un grade au plus 2, donc trois variables. L'apport du présent document est une construction explicite, accompagnée de contrôles reproductibles ; aucune priorité nouvelle n'est revendiquée pour la borne. [Harder et Kramer-Miller, version du 14 avril 2025, proposition 4.1, p. 10](https://arxiv.org/pdf/2504.10354#page=10)

## Construction et démonstration

Posons \(c_r(k)=(r)_k/k!\). Écrivons \(r=p/q\), où \(p\in\mathbb Z\) et \(q\ge1\), puis définissons

\[
D_r(v)=\frac{1-(1-v)^q}{v},
\qquad U_r(v)=q(1-v)^{q-p-1}.
\]

La première expression est un polynôme de terme constant \(q\). La seconde est rationnelle et régulière à l'origine ; son exposant peut être négatif. Le changement de variable formel

\[
u=1-(1-v)^q=vD_r(v),\qquad du=q(1-v)^{q-1}dv
\]

a un coefficient linéaire non nul. Il transforme le résidu de \((1-u)^{-r}/u^{k+1}\) en celui de \(U_r(v)/(v^{k+1}D_r(v)^{k+1})\). Ainsi, pour tout entier \(k\ge0\),

\[
\boxed{c_r(k)=[v^k]\frac{U_r(v)}{D_r(v)^{k+1}}.}
\tag{1}
\]

Ce calcul vaut aussi pour \(p\le0\) : les puissances utilisées sont des séries formelles de terme constant 1.

Introduisons la fraction rationnelle

\[
H(v,z)=\frac{U_r(v)D_r(v)^{\ell-1}}{D_r(v)^\ell-z}.
\]

Son expansion en \(z\) donne \([z^n]H=U_rD_r^{-\ell n-1}\), puis, par (1),

\[
[v^{\ell n}z^n]H=c_r(\ell n).
\tag{2}
\]

Pour ramener l'exposant \(\ell n\) à \(n\), décomposons la série suivant les classes des exposants de \(v\) modulo \(\ell\) :

\[
H(v,z)=\sum_{j=0}^{\ell-1}v^jH_j(v^\ell,z).
\]

Chaque \(H_j\) est rationnelle et régulière à l'origine. En effet, écrivons \(H=N/B\) avec \(N,B\in\mathbb Q[v,z]\) et \(B(0,0)\ne0\). Dans la base \(1,v,\ldots,v^{\ell-1}\), avec \(x=v^\ell\), la multiplication par \(B\) est représentée par une matrice polynomiale en \(x,z\). À l'origine, elle est triangulaire de diagonale constante \(B(0,0)\). Son déterminant ne s'annule donc pas. La règle de Cramer exprime les \(H_j\) comme des quotients réguliers. En particulier, (2) devient

\[
[x^nz^n]H_0(x,z)=c_r(\ell n).
\tag{3}
\]

Construisons de même \(D_s(y)\) et \(U_s(y)\). Une fraction répondant à l'énoncé est

\[
\boxed{F(x,y,z)=\frac{U_s(y)}{D_s(y)}
H_0\!\left(x,\frac{Cz}{D_s(y)}\right).}
\tag{4}
\]

Pour le vérifier, écrivons \(H_0=\sum_{n\ge0}h_n(x)z^n\). Le coefficient de \(z^n\) dans (4) est

\[
C^nh_n(x)\frac{U_s(y)}{D_s(y)^{n+1}}.
\]

Les extractions en \(x^n\) et \(y^n\), données par (3) et (1), fournissent bien \(C^nc_r(\ell n)c_s(n)\). La substitution est licite puisque \(Cz/D_s(y)\) a un terme constant nul. Comme \(D_s(0)\ne0\), la suppression des dénominateurs internes laisse un dénominateur final non nul à l'origine. Aucun choix de racine de l'unité n'intervient dans cette construction.

## Quatre spécialisations cubiques

Prenons \(r=p/3\), \(s=h/3\), avec \(p,h\in\{1,2\}\), \(\ell=3\) et \(C=729\). La triplication donne

\[
c_{p/3}(3n)=
\frac{(p/9)_n((p+3)/9)_n((p+6)/9)_n}
{(1/3)_n(2/3)_n n!}.
\]

Les facteurs \(27^n\) du numérateur et de \((3n)!\) se compensent. Le produit par \(c_{h/3}(n)\) annule le paramètre \(h/3\) au dénominateur. On obtient les quatre séries hypergéométriques suivantes, toutes évaluées en \(729z\), avec un autre paramètre inférieur égal à 1.

| \(p\) | \(h\) | Paramètres supérieurs | Paramètre inférieur non entier | Premiers coefficients |
|---|---|---|---|---|
| 1 | 1 | \(1/9,4/9,7/9\) | \(2/3\) | \(1,42,13104,5705700\) |
| 1 | 2 | \(1/9,4/9,7/9\) | \(1/3\) | \(1,84,32760,16302000\) |
| 2 | 1 | \(2/9,5/9,8/9\) | \(2/3\) | \(1,120,47124,23483460\) |
| 2 | 2 | \(2/9,5/9,8/9\) | \(1/3\) | \(1,240,117810,67095600\) |

L'existence de diagonales pour ces quatre cas est publiée dans les travaux repris par le corollaire 3 de Bostan et Yurkevich. La version 2 du 5 juin 2021 de ce corollaire contient 16 cas ; les quatre ci-dessus en font partie. [Bostan et Yurkevich, §3.2](https://arxiv.org/html/2008.12809v2#S3.SS2)

Voici des numérateurs et dénominateurs entièrement explicites. Posons

\[
\begin{aligned}
D&=3-3y+y^2,\\
A_0&=(27-81x+x^2)D-729z,\\
A_1&=(-81+36x)D,\\
A_2&=(108-9x)D,\\
M&=\begin{pmatrix}A_0&xA_2&xA_1\\A_1&A_0&xA_2\\A_2&A_1&A_0\end{pmatrix}.
\end{aligned}
\]

Pour \(p=1\), prendre \(b=(27-63x,-81+21x,99-3x)^T\). Pour \(p=2\), prendre \(b=(27-18x,-54+3x,45)^T\). Notons \(M_p\) la matrice obtenue en remplaçant la première colonne de \(M\) par \(b\). Alors

\[
\boxed{F_{p,h}(x,y,z)=\frac{3(1-y)^{2-h}\det M_p}{\det M}.}
\tag{5}
\]

Le numérateur et le dénominateur valent tous deux \(531441=3^{12}\) à l'origine. Le cas \((p,h)=(1,1)\) correspond à A275453 ; le cas \((1,2)\) correspond à A275452, pour laquelle une formule plus petite a également été obtenue. Les deux colonnes de \(M_p\) restées inchangées contiennent chacune un facteur \(D\) : elles réalisent exactement la suppression des dénominateurs de la substitution (4).

## Ce qui a été vérifié

La démonstration générale ci-dessus a été relue indépendamment par un second agent. Ce contrôle est mathématique ; il ne constitue pas une formalisation Lean de tous les paramètres rationnels.

Un calcul séparé développe directement les quatre quotients (5) en séries de trois variables. Si \(P=\sum p_{ijk}x^iy^jz^k\), \(Q=\sum q_{ijk}x^iy^jz^k\) et \(F=P/Q=\sum f_{ijk}x^iy^jz^k\), il utilise uniquement la récurrence

\[
f_{ijk}=\frac{p_{ijk}-
\sum_{\substack{0\le a\le i,\,0\le b\le j,\,0\le c\le k\\(a,b,c)\ne(0,0,0)}}
q_{abc}f_{i-a,j-b,k-c}}{q_{000}}.
\]

Tous les calculs sont effectués sur les rationnels exacts. Pour les quatre quotients, les diagonales d'indices 0 à 12 coïncident avec la récurrence hypergéométrique et, séparément, avec \(729^nc_{p/3}(3n)c_{h/3}(n)\). Ce test fini ne remplace pas la preuve pour tout \(n\).

Le noyau univarié du cas \(s=2/3\) a aussi passé un audit Lean privé autonome sur tout entier \(k\) :

\[
[y^k]\frac{3}{(3-3y+y^2)^{k+1}}=\frac{(2/3)_k}{k!}.
\]

Le fichier audité contient ses dépendances et seulement l'import Mathlib. Il a terminé en 50,56 secondes, sans avertissement, avec les seuls axiomes standards `propext`, `Classical.choice` et `Quot.sound`. Il s'agit du lemme univarié, pas d'une nouvelle validation officielle de toute la famille ni d'une preuve racine ajoutée au catalogue.

Les sources reproductibles sont conservées dans `work/pistes-supplementaires/dec03/diagonales-famille-audit/`. Le script de calcul est `hypergeometric-cubic-four.py`, son résultat `hypergeometric-cubic-four.json`, et le fichier Lean autonome `A275453TwoThirds-audit.lean`. Le manifeste donne les empreintes exactes ; le fichier Lean a l'empreinte SHA-256 `e3864e6808d8b1ace2b610adbea2475f5edacc37c772a081de137ace225686c2`. L'archive reprend le contrôle déjà réussi, sans recompilation redondante.

Pour reproduire le contrôle rationnel depuis la racine de l'espace de travail :

```text
python -X utf8 work/pistes-supplementaires/dec03/diagonales-famille-audit/hypergeometric-cubic-four.py
```

Cette construction ne règle ni la conjecture générale de Christol ni automatiquement les autres cas du corollaire cité. En particulier, les paramètres non équidistants des suites A275454 à A275459 ne se déduisent pas des quatre spécialisations présentées ici.
