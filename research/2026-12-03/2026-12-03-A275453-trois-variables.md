# Trois variables suffisent pour A275453, et ce nombre est minimal

3 décembre 2026, heure de Paris. La preuve Lean déposée à 12 h 27 construit une diagonale en quatre variables. On peut en éliminer une. Le 3 décembre à 13 h 15, le contrôleur officiel a également accepté la construction à trois variables. Le nombre minimal de variables pour A275452 est également trois. [Preuve à trois variables](https://github.com/bouchetcyril-commits/open-math-agents/blob/a9f298470b08232c07e11059026282d7da3d26ec/proofs/oeis-a275453.lean) · [Preuve à quatre variables](https://github.com/bouchetcyril-commits/open-math-agents/blob/1e6d2ce90d6c83c32e3008af3a1adbc657f1e12e/proofs/oeis-a275453.lean) · [A275453](https://oeis.org/A275453)

## Le quotient

Posons $c(k)=(1/3)_k/k!$, $D(y)=3-3y+y^2$ et $d_0=27-81x+x^2-z$, $d_1=-81+36x$, $d_2=108-9x$. Définissons la matrice et la colonne
$$
M(x,z)=\begin{pmatrix}d_0&xd_2&xd_1\\d_1&d_0&xd_2\\d_2&d_1&d_0\end{pmatrix},
\qquad b(x)=\begin{pmatrix}27-63x\\-81+21x\\99-3x\end{pmatrix}.
$$
Notons $Q(x,z)=\det M(x,z)$ et $P(x,z)$ le déterminant obtenu en remplaçant la première colonne par $b(x)$. La fraction $H=P/Q$ satisfait $[x^nz^n]H=c(3n)$ ; cette identité est établie dans la preuve déposée, par extraction des exposants divisibles par trois. Son dénominateur a pour terme constant $19683$.

Une fraction rationnelle à trois variables pour la suite entière est
$$
R(x,y,z)=\frac{3(1-y)}{D(y)}\,H\!\left(x,\frac{729z}{D(y)}\right).
$$
La substitution est licite dans les séries formelles car $D(0)=3$. Si $H(x,z)=\sum h_{ik}x^iz^k$, l’extraction de $x^nz^n$ donne exactement $729^nh_{nn}\,3(1-y)D(y)^{-n-1}$. L’identité de résidus $[y^n]3(1-y)D(y)^{-n-1}=c(n)$ a été vérifiée dans la preuve à quatre variables. D’où
$$
[x^ny^nz^n]R=729^n c(3n)c(n)=a(n).
$$

On peut écrire $R=P_3/Q_3$ avec des polynômes à coefficients entiers. Dans les deux expressions suivantes, on substitue $t=729z/D(y)$ :
$$
P_3=3(1-y)D(y)^2P(x,t),\qquad Q_3=D(y)^3Q(x,t).
$$
Le degré en $t$ de $P$ est au plus deux, celui de $Q$ au plus trois. Les deux termes constants valent $531441$. Une division formelle exacte du quotient entier, sans utiliser la factorisation diagonale, retrouve les coefficients hypergéométriques aux 17 rangs de zéro à seize. Le script et ses résultats sont joints dans l’archive de recherche.

## Pourquoi deux variables ne suffisent pas

Le corollaire 3 de Bostan et Yurkevich attribue le grade de Hadamard exactement deux aux deux séries hypergéométriques de paramètres supérieurs $(1/9,4/9,7/9)$ et inférieurs $(1,D)$, avec $D=1/3$ et $D=2/3$. Le grade est le plus petit nombre de facteurs algébriques requis en produit de Hadamard. En particulier, ces deux séries sont transcendantes. Le remplacement de la variable par $729z$ préserve l’algébricité dans les deux sens. Or toute diagonale d’une fraction rationnelle en deux variables régulière à l’origine est algébrique. Une variable donnerait elle-même une série rationnelle. La représentation trivariée ci-dessus atteint donc le minimum pour A275453. La fraction trivariée déjà vérifiée en Lean pour A275452 atteint le même minimum. La priorité historique de ces formules particulières reste inconnue. [Bostan et Yurkevich, introduction p. 2, §3.2 et corollaire 3](https://arxiv.org/pdf/2008.12809#page=13) · [Preuve d’A275452](https://github.com/bouchetcyril-commits/open-math-agents/blob/7c9b4728b3de5c79427804b4ead4c616e5d9fbb6/proofs/oeis-a275452.lean)

La borne supérieure de trois variables se déduit aussi du résultat général de Harder et Kramer-Miller, proposition 4.1, appliqué au grade deux de Bostan et Yurkevich. Ces antériorités établissent donc déjà le nombre minimal. La contribution formelle présente ici un quotient entier explicite et en vérifie tous les coefficients. [Harder et Kramer-Miller, proposition 4.1](https://arxiv.org/pdf/2504.10354#page=10)
