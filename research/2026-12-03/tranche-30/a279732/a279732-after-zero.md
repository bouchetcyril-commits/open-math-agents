# Terme après le zéro exact A279732

3 décembre 2026, contrôle privé réussi : sortie 0, 39.56 s, aucun avertissement, trois axiomes standards. Les calculs fermés et l’identité du littéral ne dépendent d’aucun axiome. Aucun module antérieur modifié.

Posons K=liftMany 12 888, H=offsetMany 12 888 494 et J=T_K+H, où T_K=K(K+1)/2. Le module indépendant A279732AfterZero.lean importe A279732DecimalZero.

Le reste suivant est r_(J+1)=H+1 : la récurrence donne rem(J+1−C(r_J)); r_J=0 et C(0)=0 donnent rem(T_K+H+1)=H+1 puisque H+1≤K.

Le littéral H+1 possède 5 424 chiffres. SHA-256 des seuls chiffres, sans fin de ligne : `0563ef77912fbeae6985f7eb2bc9c7a5d01626ee8ff9e6043c9004d6c10f0043`. Il commence par 439471774316884377821278839757801112299515603366450823448355 et finit par 435508193790204915055300065704428673831405529322098768451230. La récurrence entière utilisée pour le calcul indépendant est k←k(k+1)/2+k, h←d*k+h, pour d=12,…,1, avec les anciennes valeurs de k dans le calcul de h.

## Identité avant le zéro — preuve papier seulement

L’identité C(r_(J−1))=H découle des propriétés déjà certifiées, sans calcul de l’orbite :

1. H+1≤K et K>0 impliquent J−1<T_(K+1), donc r_(J−1)≤K.
2. La propriété Seed0K, obtenue par descend_exact, assure C(x)+1≤K pour tout x≤K. Ainsi c=C(r_(J−1))<K.
3. La récurrence en J−1 et r_J=0 donnent J=T_b+c pour un entier b.
4. Comme J<T_(K+1), b≤K. Si b<K, alors T_b≤T_(K−1) et J=T_K+H=T_(K−1)+K+H donnent c≥K, contradiction.
5. Donc b=K et c=H.

La dernière identité n’est pas incluse dans l’audit Lean du module indépendant. Elle ne prétend pas déterminer la valeur de r_(J−1), seulement son coût C. Aucun énoncé d’infinité des zéros n’en découle.
