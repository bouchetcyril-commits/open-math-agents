# Reproduire le certificat du zéro exact d'A279732

État au 3 décembre 2026 : quatre modules vérifiés en privé par le noyau Lean,
sans avertissement et sans axiome de calcul natif. Le résultat autonome
ci-dessous n'a pas été soumis au contrôleur officiel comme un fichier de preuve
distinct. La réduction officielle est gérée séparément.

## Résultat exact

Le théorème `A279732Forcing.certified_exact_zero` énonce :

```lean
A279732Canonical.r
  (A279732Canonical.tri (A279732Forcing.liftMany 12 888) +
    A279732Forcing.offsetMany 12 888 494) = 0
```

Ici `liftMany` itère `g(K)=K(K+3)/2`. Pour les offsets, commencer par
`K₁₂=888`, `H₁₂=494`, puis poser
`K_(q−1)=g(K_q)` et `H_(q−1)=qK_q+H_q` pour q=12,…,1.
Le rang est `J=T_(K₀)+H₀`. Son écriture décimale a 21 694 chiffres. Le quatrième
module prouve par `rfl`, sans aucun axiome, qu'elle est égale à cette expression.
Il conclut ensuite `r J_decimal = 0`, sans parcourir la trajectoire jusqu'à J.

## Sources à conserver

Les quatre fichiers sont dans `lib/`, et se compilent dans cet ordre :

| Module Lean | Source SHA-256 | Taille |
|---|---|---:|
| `A279732CertificateBase` | `2e969c12633c47fe2d0cc4884ae68ef0b3aaba2efd3a968214524510f22f3f9a` | 31 155 octets |
| `A279732Certificate12` | `ae1811dffa510392c33815ac1ecf466d59021f0faf59fa1e4bc48233055d0b44` | 404 825 octets |
| `A279732ExactZero` | `a9ba813044bf1534800bc065be356cc42362979626dd209a0ec62bf6ceb12588` | 4 055 octets |
| `A279732DecimalZero` | `5de9fca548132f71d2ba939f97e39bf29a2e52cb2aaec4009be7fc1fdd0fb889` | 22 198 octets |

Le premier contient le mécanisme canonique, le transport, le calcul rapide
prouvé égal au calcul canonique, le transport des offsets et le vérificateur
de traces exactes. Le deuxième contient le certificat découpé en groupes de
25 états et prouve `Seed 12 888` ainsi que `ExactHit (F 12) 888 494`.
Le troisième raccorde ces résultats à la suite canonique. Le quatrième
certifie l'écriture décimale fournie et le zéro à cet indice.

Les fichiers `.olean` voisins accélèrent les vérifications, mais ne remplacent
pas ces quatre sources. Les anciens fichiers `*-audit.lean` et les prototypes
du dossier ne sont pas nécessaires à cette reproduction. Ne pas importer en
plus l'ancien certificat non exact : certains noms de théorèmes sont communs.

## Dépendances

- Lean `leanprover/lean4:v4.33.1`.
- Mathlib au commit `0df444a360eaa60ab8c11dca51a86af692955474` et ses dépendances.
- Le module du projet `OMAReductions.R_oeis_a279732_R1`, qui importe
  `OMAStatements.S_oeis_a279732`. Leurs empreintes de sources sont enregistrées
  dans `exact-zero-validation.json`.

Ces deux modules du projet sont inclus sous `lib/OMAStatements/` et
`lib/OMAReductions/`, identiques octet par octet au manifeste initial.
Le script ci-dessous les construit avant les quatre certificats. Ils sont
les seuls prérequis locaux du premier module ; les
modules suivants importent respectivement `A279732CertificateBase`,
`A279732Certificate12` et `A279732ExactZero`.

## Reproduction portable en une commande

Prérequis : Python 3.9 ou ultérieur et un projet Lake existant dont
`lean-toolchain` et `lake-manifest.json` épinglent les versions ci-dessus,
avec les dépendances Mathlib déjà construites. `lake` doit être sur le PATH,
ou son chemin peut être fourni par `--lake`.

```text
python /chemin/du/dossier/a279732/reproduce.py --project /chemin/du/projet-lean
```

Cette commande vérifie les empreintes, construit successivement les deux
prérequis puis les quatre certificats et écrit les journaux dans
`portable-build/`. `--build-dir CHEMIN` choisit un autre répertoire.
`--dependencies-only` limite le contrôle aux prérequis et au test d'import.
Les six sources et les quatre anciens `.olean` ne sont pas réécrits.

Le script utilise l'environnement de `lake env`. Comme Lake place son propre
cache avant un `LEAN_PATH` hérité, il réentre brièvement dans Python après
`lake env`, puis place le répertoire de construction indépendant en tête avant
d'appeler le compilateur `lean` choisi par Lake. Cela évite de charger
silencieusement d'anciennes copies des deux modules du projet. `lean --deps`
vérifie leurs chemins effectifs, puis un fichier-test les importe réellement.
Le résultat est enregistré dans `prerequisite-imports.json`.

Les compilations sont séquentielles, avec une limite de 300 secondes par
module. Sous Windows et Linux, le script maintient aussi le plafond de 5 Gio
et la réserve système de 8 Gio. Sur les autres systèmes, seul le délai est
contrôlé ; aucune validation sur ces systèmes n'est revendiquée ici.
Les sources tierces et leur licence sont documentées dans `DEPENDENCIES.md`.

Test effectué sous Windows le 3 décembre 2026 avec `--dependencies-only`
dans le répertoire neuf `portable-isolation-check/` : les deux compilations
et le test d'import sont PASS, respectivement en 40,07 s, 41,57 s et 40,56 s.
`lean --deps` sélectionne bien les deux `.olean` de ce répertoire indépendant.
Les journaux, chemins effectifs et mesures sont conservés dans ce répertoire.
Les quatre certificats n'ont pas été recompilés une nouvelle fois par ce
script portable ; leurs contrôles complets précédents restent ceux consignés
ci-dessous. Le script portable et ses commandes n'ont pas été testés sur Linux
ou macOS.

## Commandes effectivement utilisées dans cet espace de travail

Exécuter depuis la racine de l'espace de travail, sous PowerShell. Le programme
`compile-a279732-limited.py` configure `LEAN_PATH` avec le dossier `lib` ci-dessus,
le cache de FormalConjectures et ses paquets. Il maintient un plafond de 5 Gio
par processus et une réserve système de 8 Gio. Les quatre appels sont séquentiels.

```powershell
C:/Python314/python.exe -X utf8 work/verifier-candidates/compile-a279732-limited.py work/tranche30/a279732/lib/A279732CertificateBase.lean --root=work/tranche30/a279732/lib -o work/tranche30/a279732/lib/A279732CertificateBase.olean
C:/Python314/python.exe -X utf8 work/verifier-candidates/compile-a279732-limited.py work/tranche30/a279732/lib/A279732Certificate12.lean --root=work/tranche30/a279732/lib -o work/tranche30/a279732/lib/A279732Certificate12.olean
C:/Python314/python.exe -X utf8 work/verifier-candidates/compile-a279732-limited.py work/tranche30/a279732/lib/A279732ExactZero.lean --root=work/tranche30/a279732/lib -o work/tranche30/a279732/lib/A279732ExactZero.olean
C:/Python314/python.exe -X utf8 work/verifier-candidates/compile-a279732-limited.py work/tranche30/a279732/lib/A279732DecimalZero.lean --root=work/tranche30/a279732/lib -o work/tranche30/a279732/lib/A279732DecimalZero.olean
```

Dans un autre environnement, inclure `lib` et les chemins des modules prérequis
dans `LEAN_PATH`, puis appliquer les mêmes commandes `lean --root=... -o ...`
aux quatre sources, dans le même ordre.

## Résultats des contrôles

| Module | Durée | Pic de mémoire | Résultat |
|---|---:|---:|---|
| Base | 43,55 s | 3 792 429 056 octets | PASS |
| Certificat exact | 125,12 s | 4 151 123 968 octets | PASS |
| Zéro exact | 43,05 s | 3 435 290 624 octets | PASS |
| Écriture décimale et zéro | 41,05 s | 3 392 643 072 octets | PASS |

Pour `J_decimal_eq`, `#print axioms` ne liste aucun axiome. Pour le zéro
canonique et le zéro décimal, il ne liste que
`propext`, `Classical.choice`, `Quot.sound`.
Les journaux figés sont `A279732CertificateBase-pass.log`,
`A279732Certificate12-pass.log`, `A279732ExactZero-pass.log` et
`A279732DecimalZero-pass.log`, avec leurs fichiers `-run.json`. Les manifestes
sont `exact-zero-validation.json` et `decimal-zero-validation.json`.

L'écriture décimale indépendante de J est `exact-hit-independent-rank.txt`.
Son SHA-256 sans fin de ligne est
`87d8eda4beda12a9f613200da276fadc04a402184df743b6c47831148613fdad`.
La preuve sur papier des indices est `exact-hit-independent-review.md`.
Le contrôle octet par octet du littéral Lean avec `rang-exact-decimal.txt` et
le calcul indépendant est archivé dans `decimal-literal-input-audit.json`.

## Portée et provenance

Les définitions du problème viennent de l'énoncé du projet crédité à
`@max-otc` et de la réduction triangulaire de `@minimumnz`, portant sur
[OEIS A279732](https://oeis.org/A279732). Le transport des graines et les
certificats du présent dossier sont des développements locaux de cette session.
La relecture et le calcul indépendant des indices sont archivés séparément.

Ce résultat ne prouve pas qu'il existe des graines à des poids arbitrairement
grands. Il ne résout donc pas l'infinité des retours nuls de la récurrence,
ni la conjecture racine sur les sommes partielles de la suite gloutonne.
