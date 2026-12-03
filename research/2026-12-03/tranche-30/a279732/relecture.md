# Relecture indépendante du transport A279732

3 décembre 2026. Lecture de `forcing-lift.md` et du raccord canonique dans `exact-zero-obstruction.md`. Aucun défaut d’indice ou de quantification repéré : le cas initial 0 est isolé ; sinon h* ≥ 1 autorise les deux estimations successives de l’état précédent. Elles imposent h* ≥ B−E, puis h* ≥ B. À l’instant B−1, l’état appartient bien à [T_K,N−1], et le changement de variables donne exactement la récurrence de poids d+1, pour chacun des états initiaux. La marge de transport devient au plus (q+1)K−2q et permet les douze transports.

Contrôle entier indépendant : les 888 trajectoires de la graine P₁₂(888) franchissent toutes par égalité ; le maximum du coût vaut 681, la marge vaut 50 et le dernier premier franchissement survient à l’offset 494. Le script recalcule les coûts directement par les chiffres triangulaires pondérés, sans réutiliser les tableaux du premier agent.

Pour K = g¹²(888), l’indice du bloc a **10 847 chiffres** et son début T_K **21 694 chiffres**. La fenêtre générale [T_K,T_K+⌈√(32K)⌉] a une largeur à **5 425 chiffres** ; le majorant de coût obtenu par les transports donne aussi une fenêtre sûre, à **5 424 chiffres**. Ne pas confondre ces largeurs avec la longueur K+1 du bloc triangulaire complet. Le hachage décimal de K concorde avec le contrôle précédent.

Portée : preuve sur papier du lemme universel, contrôle fini exact en Python de cette graine et arithmétique des tailles. Cette relecture ne certifie pas Lean, ne fixe pas le rang exact du zéro canonique et ne démontre ni des graines de poids arbitraire ni l’infinité des zéros. Reproduction : `relecture-controle.py`, résultat `relecture-controle.json`.
