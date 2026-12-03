# Optimalité exacte du paramètre de Laplace

3 décembre 2026, 16 h 35, heure de Paris. Recherche privée ; aucune nouvelle soumission et aucune priorité mathématique revendiquée.

Pour b>0, u,v∈ℝᵈ et ε∈ℝ, le noyau Lean a vérifié l’équivalence

\[
\bigl[\forall S\text{ mesurable},\ \mu_{b,u}(S)\le e^\varepsilon\mu_{b,v}(S)\bigr]
\quad\Longleftrightarrow\quad \|u-v\|_1\le\varepsilon b.
\]

Les mesures et la distance sont exactement celles de `OMAStatements.S_arxiv_2605_16906`, sans utiliser le théorème racine non prouvé. Le résultat inclut d=0 et ne suppose pas ε positif.

Pour la nécessité, choisir R=∏ᵢRᵢ avec Rᵢ=[uᵢ−1,uᵢ] si uᵢ≤vᵢ, et Rᵢ=[uᵢ,uᵢ+1] sinon. Son volume vaut 1. Pour z∈R, on a exactement ‖z−v‖₁=‖z−u‖₁+‖u−v‖₁, donc

\[
\mu_{b,u}(R)=e^{\|u-v\|_1/b}\mu_{b,v}(R),
\qquad 0<\mu_{b,v}(R)<\infty.
\]

L’annulation de cette masse impose la borne nécessaire. Le sens suffisant reprend l’inégalité triangulaire du module privé racine `work/tranche30/arxiv-2605.16906.lean`. Il s’agit d’un raffinement formel exact du mécanisme standard, pas d’une nouvelle résolution de l’article cité par l’énoncé.

Code : `LaplaceOptimality.lean`. Théorèmes principaux : `sharp_privacy_iff`, `rectangle_mass_ratio`, `rectangle_mass_pos_finite`, `volume_rectangle`. Audit privé exact : sortie0, 43,55 s, pic3 387 432 960 octets, réserve physique minimale12 560 039 936 octets, aucun avertissement ; uniquement `propext`, `Classical.choice`, `Quot.sound`. Reçus : `LaplaceOptimality.log` et `LaplaceOptimality-run.json`.

Limite : b=0 n’est pas inclus dans cette équivalence ; la branche de Dirac de l’énoncé initial reste traitée séparément dans sa preuve racine.
