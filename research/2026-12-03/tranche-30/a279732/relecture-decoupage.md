# Relecture indépendante du découpage de H2

Vérifié le 2026-12-03T15:42:07.989302+00:00 (UTC), sans nouvelle compilation.
Source : `work/tranche30/oeis-a279732.R1.H2.R1.lean` ; SHA-256 `d756ef0123e0548ab8c37de0ebfa2e5c17777ab774f9085ebfd741eae21d7c02`.

Aucun défaut matériel repéré. H1 fixe un mécanisme A,C,r satisfaisant exactement les identités du parent, puis garantit un retour nul dans le bloc d'indice g^d(K) pour chaque graine satisfaisant la marge et la barrière de premier franchissement. H2 demande ces graines à des poids d non bornés pour tous les coûts admissibles. Dans main, N<d et d+K≤j donnent strictement N<j. La même paire A,C choisie par H1 est bien celle utilisée dans H2 ; aucun échange illégitime de quantificateurs.

La barrière quantifie toutes les trajectoires finies restées strictement sous K : elle interdit un dépassement au premier franchissement. Avec la marge, chaque étape préliminaire reste naturelle. Pour un K fixé, son contrôle est fini puisque F est borné sur [0,K] et toute trajectoire doit franchir au plus tard au maximum de F. La formulation ne prétend pas que chaque graine existe.

Portée à rendre explicite à la communauté : la feuille H2 est une condition suffisante encore ouverte, plus structurée que l'infinité des retours ; aucune réciproque n'est établie. Les graines vérifiées aux poids 1…12 ne démontrent pas les poids non bornés. Le transport démontré est livré séparément comme preuve de H1. L'identification initiale des stades reste créditée à minimumnz et rothsa, sans revendication nouvelle sur cette partie.

Contrôle d'antériorité : recherche racine individuelle fraîche complète (titre+corps), 2PR :57383 et141115 ; leurs corps ne revendiquent pas ce transport. Le board racine frais contient seulement les3notes612558,614655,1019784, annonçant le mécanisme et laissant les retours infinis ouverts. Les recherches exactes H2 et H2.R1 sauvegardées sont également vides. Evidence : `work/tranche30/pistes/preflight-a279732-review/`.

Limite : le dossier de recherche antérieur lié par minimumnz, commit4907a4e721b9c6140d36488306438954442e3af1/research/factorial-carry, reste inaccessible (HTTP429haproxy, nouvelle tentative bornée). Il n'est donc pas possible d'exclure un lemme non annoncé dans ce dossier. Aucune priorité absolue n'est certifiée.
