# Reste canonique juste avant le zéro certifié

3 décembre 2026. Résultat d'abord contrôlé sur papier et par un calcul indépendant, puis **validé en Lean privé** dans `A279732ExactEndpoint.lean` : 45,06 s, aucun avertissement, seuls `propext`, `Classical.choice`, `Quot.sound`.

Posons K₀=liftMany(12,888), H₀=offsetMany(12,888,494) et J=T(K₀)+H₀. Alors

\[
r(J-1)=K_0-147.
\]

La convention d'indice compte : pour chacune des 887 valeurs initiales positives du bloc 888, la récurrence abstraite x(i+1)=888+i−F₁₂(x(i)) donne

\[
x_{492}=788,\quad x_{493}=800,\quad x_{494}=741,
\quad F_{12}(741)=494.
\]

La mise à jour suivante donne x₄₉₅=888, hors du bloc. Ce n'est pas le reste canonique suivant : celui-ci vaut zéro après changement de quotient triangulaire. La valeur 741 est donc l'état **x_h avec h=494**, et non x₄₉₃.

Dans `exact_transport`, la trajectoire réduite est w_i=x_(B+i)−T_K et l'état terminal vérifie x_h=T_K+w_(h−B). La nouvelle frontière vaut T_K+K. Ainsi son déficit terminal est exactement K−w_(h−B), égal au déficit réduit. Le lemme assure en outre w₀>0 ; les 887 états initiaux énumérés couvrent donc aussi la trajectoire issue de chacun des douze transports. Le déficit 888−741=147 se conserve à chaque relèvement.

Enfin `ExactCanonical` définit x_i=r(T(K₀)+i−1) et son premier franchissement est h=H₀. L'état x_h est donc r(J−1), ce qui démontre l'identité annoncée sur papier. Cette conclusion repose sur la lecture de ces constructions, pas sur la seule égalité C(K₀−147)=H₀ : cette dernière, vérifiée séparément, ne suffirait pas à identifier un état de l'orbite.

Le script autonome `precedent-exact.py` réévalue A et C récursivement, énumère intégralement les 887 trajectoires du petit bloc, puis transporte exactement les états terminaux. Il contrôle à chacun des treize niveaux le déficit 147 et l'identité F_d(x_h)=h. Il retrouve aussi, octet pour octet, le décimal de J déjà archivé ; il ne parcourt pas l'orbite jusqu'à J.

Le décimal de r(J−1) est sauvegardé sans fin de ligne dans `precedent-exact-decimal.txt` : **10 847 chiffres**. SHA-256 des seuls chiffres ASCII :

`7c62f411979cee0fb41b4b6b82d1d263ad6918eda0ac9b16aa58383c093cf0c7`.

Le reçu détaillé est `precedent-exact.json`. Aucun nouveau résultat d'infinitude, ni raccord inconditionnel à la suite gloutonne, n'est affirmé ici.

L'audit formel est conservé séparément dans `exact-endpoint-validation.json`. Il utilise un raccourci différent de l'énumération Python : le certificat noyau prouve que les seuls x<888 avec F₁₂(x)=494 sont 431 et 741 ; le budget de la graine et la dernière transition imposent x₄₉₄≥650, donc x₄₉₄=741. Le nouveau prédicat `ExactEndpoint` transporte ensuite l'offset **et** le déficit147. Le théorème `certified_previous_decimal` établit exactement `r (J_decimal - 1) = liftMany 12 888 - 147`, en important le module du rang décimal déjà validé et sans modifier les quatre modules antérieurs.
