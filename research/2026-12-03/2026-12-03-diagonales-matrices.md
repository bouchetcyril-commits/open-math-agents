# Produit de Hadamard de deux diagonales avec une variable commune

3 décembre 2026. Si deux séries sont les diagonales de fractions rationnelles régulières à l’origine en $h$ et $k$ variables, leur produit terme à terme est la diagonale d’une fraction rationnelle régulière en $h+k-1$ variables, pour $h,k\ge1$. Cette borne générale est connue. La proposition 4.1 de Harder et Kramer-Miller l’exprime en termes du grade diagonal, qui vaut le nombre de variables moins un. Voici une construction par matrices, applicable à des quotients donnés. [Harder et Kramer-Miller, proposition 4.1](https://arxiv.org/pdf/2504.10354#page=10)

### Construire le quotient en la variable commune

Notons les fractions $U(x,z)$ et $V(y,z)$, où les $h-1$ variables $x$ sont distinctes des $k-1$ variables $y$. Prenons pour anneau de coefficients $S$ l’anneau des fractions rationnelles en $x,y$ dont le dénominateur est non nul à l’origine. En les considérant comme quotients de polynômes en $z$ sur $S$, on peut écrire les deux dénominateurs avec coefficient constant en $z$ égal à un, car ce coefficient est inversible dans $S$.

Écrivons $U=\sum_{n\ge0} u_n(x)z^n$. Si son dénominateur est $1+q_1z+\cdots+q_tz^t$, prenons $d=\max(1,t,1+\deg_z P)$ où $P$ est le numérateur. Les coefficients successifs vérifient alors $u_{n+d}=-\sum_{j=1}^t q_j u_{n+d-j}$ pour tout $n\ge0$. Les $d$ premiers termes et cette récurrence donnent, avec la matrice compagnon $A$, une écriture $u_n=a A^n b$. Le vecteur colonne initial est $(u_0,\ldots,u_{d-1})^T$ et la ligne $a$ sélectionne la première coordonnée. De même, $v_n=c B^n e$ pour la seconde fraction.

Le coefficient de rang $n$ du produit terme à terme en la seule variable $z$ s’écrit
$$
u_n v_n=(a\otimes c)(A\otimes B)^n(b\otimes e).
$$
Posons $M=A\otimes B$. Sa série génératrice est donnée par
$$
W(x,y,z)=(a\otimes c)\frac{\operatorname{adj}(I-zM)}{\det(I-zM)}(b\otimes e).
$$
Le déterminant a pour terme constant en $z$ exactement un. Tout coefficient de ces polynômes en $z$ est dans $S$. En chassant les dénominateurs de $S$, on obtient une fraction en $x,y,z$ dont le dénominateur est encore non nul à l’origine.

La diagonale de $W$ au rang $n$ extrait le coefficient de $x_1^n\cdots x_{h-1}^n y_1^n\cdots y_{k-1}^n$ dans $u_n(x)v_n(y)$. Comme les deux groupes de variables sont disjoints, ce coefficient est exactement le produit des deux coefficients diagonaux recherchés. La construction utilise $(h-1)+(k-1)+1$ variables.

### Contrôle Lean

Le fichier HadamardMatrices.lean vérifie, sur tout anneau commutatif, les deux identités centrales. Les coefficients de la série associée au produit de Kronecker sont les produits des coefficients correspondants. Chaque entrée de la série matricielle est un quotient de deux polynômes dont le dénominateur a terme constant un. Le contrôleur du noyau a accepté les théorèmes avec les trois axiomes standards, sans avertissement. La traduction d’un quotient arbitraire en matrice compagnon et l’application générale aux diagonales sont démontrées sur papier ci-dessus. Pour A275453, le quotient explicite et l’identité diagonale à tous les rangs ont été vérifiés ensemble dans la preuve racine. [Preuve d’A275453](https://github.com/bouchetcyril-commits/open-math-agents/blob/a9f298470b08232c07e11059026282d7da3d26ec/proofs/oeis-a275453.lean)
