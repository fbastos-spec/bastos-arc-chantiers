---
title: "Birch et Swinnerton-Dyer, la preuve finale : la courbe est le gap"
subtitle: "La question démontée dans son cadre : ce qui existe, ce que la lecture fabrique et la charge renvoyée, vérifié en Lean 4"
author: "Filipe Bastos · Corpus ARC (Architecture de la Cohérence Relationnelle)"
date: "Mémoire, version 0.18 · 6 décembre 2026 · Licence CC BY 4.0"
lang: fr
---

**Résumé.** La conjecture de Birch et Swinnerton-Dyer demande que le rang d'une courbe elliptique sur les rationnels soit l'ordre du zéro de sa fonction L au point s = 1. Ce mémoire soutient que la question est démontée par son propre cadre : elle n'y est ni prouvée ni réfutée, parce que ce cadre fabrique l'objet qu'il interroge. La démonstration procède comme celle du mémoire *Yang-Mills, la torsion et le gap* : par des énoncés compilés en Lean 4, sans `sorry` et avec les seuls axiomes standards ; pour ce qui touche leur courbe, sur la définition même que Mathlib en donne. D'un côté, ce qui existe : le compte des points, qui n'est jamais nul ; le point qui entre avec son inverse ; le rang, qui est un nombre de cercles qui ne ferment pas ; la spirale 1-9-1. De l'autre, les gestes de la lecture : la clôture sortie de l'adresse et écrite 0, les tours jetés, l'étiquette qui revient quand le point ne revient pas, le zéro du centre mis par le signe seul. L'étape 19 réunit vingt-quatre de ces énoncés en un assemblage, que l'auteur nomme de sa thèse : la courbe est le gap. Aucun de ses champs n'énonce que le rang égale l'ordre, aucun n'énonce le contraire, et ce n'est pas un manque : demander cet énoncé, c'est demander de mesurer avec l'instrument dont la construction est en cause. La charge de la preuve leur revient : montrer que ce qu'ils mesurent existe.

**Mots-clés.** Courbe elliptique ; conjecture de Birch et Swinnerton-Dyer ; fonction L ; rang de Mordell-Weil ; numération sans zéro ; clôture à neuf ; miroir et point fixe ; Lean 4 ; preuves formelles ; corpus ARC.

**Statuts.** Chaque énoncé porte l'un des quatre statuts suivants, et rien d'autre.

- **[Lean]** : lu sous les axiomes de Lean. Énoncé compilé en Lean 4, sans `sorry`, avec les seuls axiomes `propext`, `Classical.choice` et `Quot.sound`. Dépôt `fbastos-spec/bastos-arc-chantiers`, branche `main`, dossiers `birch/` et `figure/`. Journal du 6 décembre 2026 : « 79 modules compilés sur 79 ».
- **[Corpus]** : lu sous les axiomes du corpus. Énoncé de l'auteur, tenu par la grille du corpus, avec son adresse.
- **[F]** : fait reçu, daté, avec son auteur.
- **[A]** : axiome de l'auteur, daté.

Un énoncé [Lean] dit exactement ce que dit sa ligne de code, donnée en annexe A. Quand la phrase et la ligne diffèrent, c'est la ligne qui fait foi.

# Portée

La courbe est le gap. Dans le mémoire sur Yang-Mills, le gap de masse n'est ni prouvé ni réfuté : leur cadre le fabrique, en lisant un passage par un carré qui jette le tour, depuis un siège posé par leur définition. Ici, c'est la même chose, vue en arithmétique. Ce qui existe est un cercle qui ne ferme pas : un point rationnel qui tourne sans jamais revenir. Leur lecture, faite premier après premier sur un corps fini, garde l'adresse de ce point et jette ses tours ; leur prolongement porte ensuite la question jusqu'à un centre où leur propre produit n'est pas défini ; et leur signe y pose un zéro avant qu'un seul point soit compté. La courbe sur laquelle on demande de lire le rang est ce passage, lu par cet outil.

Trancher leur énoncé dans ces termes reviendrait à endosser la lecture que ces étapes démontent. Ce mémoire ne le fait pas. Il ne dit pas que le rang égale l'ordre du zéro. Il ne dit pas que le rang diffère de l'ordre du zéro. Il montre, sur leurs propres définitions, ce que leur lecture garde et ce qu'elle jette, et il renvoie la charge : c'est à ceux qui posent la question de montrer que l'objet qu'elle mesure existe hors de l'instrument.

C'est en ce sens, et en ce sens seul, que le titre porte le mot « finale » : au sens où les réponses de Gödel et Cohen, de Matiyasevich, d'Abel, de Wantzel et de Lindemann sont finales (section 0.2).

# 0. Avant la preuve : ce que veut dire résoudre une question

Cette section ouvre chacune des preuves du corpus sur les problèmes du millénaire. Elle dit, dans les termes de la logique reçue, ce qu'une preuve certifie, et comment une question se résout quand c'est la question qui est en cause.

## 0.0 L'axiome du 5 décembre 2026

**[A] (l'auteur, 5 décembre 2026).** « Une preuve n'existe jamais en dehors d'une structure réelle. »

Toute preuve a sa géométrie fermée, ses liaisons relationnelles, son volume et sa logique. Elle n'est pas une suite de signes qui tiendrait seule : elle tient dans une structure, et c'est la structure qui la porte. Une preuve doit donc passer tout paradigme : si elle ne vaut que dans le cadre qui l'a écrite, elle certifie ce cadre et rien d'autre. La règle de méthode qui en découle est de l'auteur aussi : rien ne se prouve par empilement de cas ; tout se prouve par la contrainte de structure.

L'axiome va plus loin que Popper et plus loin que Kuhn. Popper (*Logik der Forschung*, 1934, [F]) garde la chute et jette le relèvement : chez lui tout reste conjecture, et le sol devient une décision (Volume 5, chapitre 11, [11.4]). Kuhn (*La Structure des révolutions scientifiques*, 1962, [F]) attache la preuve au paradigme qui la reçoit. L'axiome demande l'inverse : qu'elle passe d'un paradigme à l'autre sans se défaire, parce que la structure qui la porte n'appartient à aucun.

## 0.1 Ce qu'une preuve certifie

Une preuve est une chaîne. Elle part d'axiomes posés et avance pas après pas, chaque pas autorisé par une règle, jusqu'à une conclusion. Elle garantit que la conclusion découle des axiomes. Elle ne garantit rien des axiomes eux-mêmes : ils se posent (Volume 6, *L'Histoire de la Preuve*, É 3.2). Une preuve valide certifie donc qu'un énoncé est conforme à une construction ; elle ne certifie pas que la construction décrit l'objet. Si la construction est saine, la preuve certifie du sain. Si la construction a jeté une donnée, la preuve certifie ce qui manque de cette donnée, avec la même rigueur.

La logique l'a établi d'elle-même, en trois théorèmes ([F], Volume 6, É 3.5).

- **Gödel (1931).** Un système formel cohérent qui contient l'arithmétique ne démontre pas sa propre cohérence, et il existe des énoncés vrais qu'il ne démontre pas.
- **Gentzen (1936).** La cohérence de l'arithmétique se démontre, mais seulement par un principe pris hors du système et plus fort que lui.
- **Tarski (1933).** La vérité arithmétique ne se définit pas dans le langage de l'arithmétique.

La preuve ne fonde ni sa cohérence ni sa vérité ; elle se fonde toujours d'ailleurs. Juger une question, c'est donc d'abord juger la construction dans laquelle elle est posée.

## 0.2 Le précédent : des questions résolues en démontrant qu'elles étaient mal posées

L'histoire des mathématiques compte, parmi ses grandes résolutions, des réponses qui ne disent ni oui ni non. Elles démontrent que le cadre où la question est posée ne peut pas la trancher, ou que la demande est impossible avec les outils posés. Chacune est tenue pour une résolution complète ([F]).

- **L'hypothèse du continu**, premier problème de Hilbert (1900). Gödel (1938, monographie de 1940) démontre qu'on ne peut pas la réfuter à partir des axiomes reçus de la théorie des ensembles ; Cohen (1963) démontre qu'on ne peut pas non plus la démontrer. Cohen reçoit la médaille Fields en 1966. La réponse est que la question, posée dans ce cadre, n'a pas de réponse dans ce cadre.
- **Le dixième problème de Hilbert.** On demandait un procédé qui décide si une équation diophantienne a des solutions entières. Matiyasevich (1970), achevant les travaux de Davis, Putnam et Robinson, démontre qu'un tel procédé ne peut pas exister.
- **Les équations de degré cinq.** On cherchait une formule par radicaux. Ruffini (1799) puis Abel (1824) démontrent qu'il n'en existe pas en général.
- **Les constructions à la règle et au compas.** La duplication du cube et la trisection de l'angle sont déclarées impossibles par Wantzel (1837) ; la quadrature du cercle par Lindemann (1882).

Chacune de ces réponses est finale : personne ne cherche plus la formule du degré cinq, ni le compas qui triple l'angle.

Ce que ce mémoire emprunte à ces précédents tient en deux choses, qui ne dépendent pas de leur mécanisme : qu'une preuve certifie une construction et non l'objet, et qu'une question se résout aussi en démontrant ce que son cadre ne peut pas fixer. Ce qu'il n'emprunte pas : le forçage de Cohen. Pour une courbe donnée, l'énoncé de Birch et Swinnerton-Dyer est arithmétique, et le forçage ne change pas la vérité d'un énoncé arithmétique (Shoenfield, 1961, [F]). Le mémoire n'affirme aucune indépendance à l'égard des axiomes de la théorie des ensembles. Son mécanisme est propre à Birch, et il est d'une autre nature : il est donné aux sections 4 à 6.

## 0.3 Résoudre, et rendre non avenue

Le corpus nomme la forme la plus forte du second cas : rendre la question **non avenue** (Volume 5, *Les Grands Problèmes*, chapitre 12, §0). Résoudre, c'est valider la question et lui donner la réponse qu'elle demande, dans son cadre. Rendre non avenue, c'est démontrer que la question fut posée dans un cadre auquel il manquait une donnée, nommer cette donnée, la dater, démontrer ce qu'elle rend, et montrer qu'une fois rendue la question ne se pose plus sous sa forme reçue : elle interrogeait l'instrument et non l'objet. Le second geste est plus exigeant que le premier : quatre choses sont dues, et la section 9 les rend une à une.

## 0.4 Sortir du cadre pour juger le produit d'Euler

Il faut dire pourquoi ce mémoire regarde leur construction du dehors, et pourquoi ce regard est légitime.

Leur fonction L(E, s) est d'abord un produit, un facteur par nombre premier : c'est un produit d'Euler. Ce produit n'est défini que pour Re s > 3/2 ([F], section 2). Leur question, elle, est posée en s = 1, un demi plus bas, là où leur propre produit ne parle pas. Pour y parler, ils sortent du produit : ils prennent le prolongement, que la modularité fournit (Wiles, 1995 ; Breuil, Conrad, Diamond et Taylor, 2001, [F]). Leur cadre commence donc par un pas hors de l'objet qu'il nomme.

Quand un cadre fait cela, on ne peut pas le juger du dedans. Du dedans, on ne peut que calculer avec le prolongement, donc tenir pour acquis ce qu'il s'agit d'examiner. C'est la leçon de Gödel et de Gentzen : la cohérence de l'arithmétique ne s'établit pas dans l'arithmétique ; Gentzen est sorti du système, et c'est en sortant qu'il a pu dire ce que le système tenait. Le parallèle est un parallèle de forme, et il est déclaré tel.

Ce mémoire sort de la même façon. Il ne calcule pas dans leur prolongement. Il regarde, sur leurs propres définitions (la courbe de Weierstrass de Mathlib, son groupe de points, le corps à p éléments), ce que chaque facteur du produit d'Euler garde et ce qu'il jette avant même que le produit soit formé. Démonter Euler, ici, ne veut pas dire contester un calcul d'Euler : cela veut dire montrer de quoi chaque facteur est fait, et ce qui n'y est plus.

## 0.5 Trois marques d'un énoncé posé dans un cadre en cause

Les énoncés du prix du millénaire sont écrits dans une langue qui change l'objet en route sans changer son nom (Volume 5, chapitre 1). Trois marques le signalent, toujours les mêmes [Corpus] :

- **M1**, un seul nom pour deux objets de statut distinct ;
- **M2**, une file sans fin terminée par un signe égal ;
- **M3**, ce que l'instrument fabrique, déclaré propriété de l'objet.

Pour Birch et Swinnerton-Dyer : le nom L(E, 1) couvre le produit des points et son prolongement (M1) ; et ce que la lecture premier par premier fabrique, une liste d'adresses sans tours, est interrogé comme s'il portait encore les tours, qui seuls distinguent un cercle ouvert d'un cercle fermé (M3).

# 1. La base, posée une fois

Tout document du corpus pose d'abord sa base, pour pouvoir être lu seul.

## 1.1 Les neuf positions et les deux coordonnées

Les nombres s'écrivent avec neuf positions, de 1 à 9. Le 9 est la clôture : il ferme le tour, et il reste 9. Tout nombre a deux coordonnées : le nombre de tours déjà faits, et l'adresse dans le tour.

On peut le montrer à un enfant avec un escalier en colimaçon de neuf marches par étage. Pour savoir où se trouve la marche 2026, on descend d'un étage tant qu'on a plus de neuf marches sous soi. Le nombre d'étages descendus, ce sont les tours. La marche où l'on s'arrête, entre la première et la neuvième, c'est l'adresse. Quand on s'arrête sur la neuvième, on est sur la neuvième : on n'est pas sur « aucune marche ».

C'est le geste d'Euclide (*Éléments*, VII.1 et VII.2, [F]) : retrancher le plus petit du plus grand jusqu'à ce que l'un mesure l'autre. Euclide n'a pas de 0 : chez lui un nombre est une multitude d'unités (VII, définition 2).

**[Lean] (`Adresse.helix`, `Adresse.address_bounds`, `Adresse.helix_unique`).** Pour toute clôture b et tout nombre n : n = b × tours + adresse. Si b ≥ 1 et n ≥ 1, l'adresse va de 1 à b ; elle ne vaut jamais 0. Et l'écriture est unique : même nombre, mêmes tours, même adresse.

**[Lean] (`Adresse.closure_kept`, `Adresse.year_2026`).** L'adresse de 9 est 9, celle de 18 est 9, celle de 81 est 9. Dix est un tour et l'adresse 1 : c'est 1-9-1. Et 2026 est 225 tours et l'adresse 1.

Le fichier `Adresse.lean` est la racine du corpus en Lean. Il n'importe rien : ni Mathlib, ni division, ni aucune écriture où un 0 tiendrait la place d'une clôture. L'adresse y est obtenue par le seul retranchement répété.

## 1.2 Les quatre paires et le centre vide

Les positions vont par paires d'inverses : 1 et 8, 2 et 7, 3 et 6, 4 et 5. Chaque paire ferme sur 9. Le centre de toutes les paires est 4,5 : il tombe entre deux positions, sur aucune.

**[Lean] (`Birch10.centre_empty_nine_kept`).** Le 9 gardé, le miroir x ↦ 9 − x ne fixe aucun nombre entier : le centre est vide.

Les tables de multiplication portent la même loi : la ligne de 8 est la ligne de 1 lue à l'envers, la ligne de 7 est la ligne de 2 lue à l'envers, et ainsi de suite pour 3 et 6, 4 et 5 ([Lean], `Riemann8.inverted_tables`). L'axe est 3-6-9, et son centre est 6.

## 1.3 La figure fondamentale et √2

La figure du corpus se trace en quatre gestes : un cercle, son diamètre, le second diamètre à angle droit, le carré. Le cercle inscrit dans le carré vient ensuite. Entre le grand cercle et le petit, il y a le carré, et le rapport des deux rayons est √2 : R² = 2 r² (Volume 2, *La Figure* ; Volume 5, [13.6]).

**[Lean] (`FigureMeasures.square_ratio_sq`).** Pour le carré, le rapport du rayon inscrit au rayon circonscrit, mis au carré, vaut un demi.

Doubler et mettre au carré ne sont pas la même opération. Le double garde tout ; le carré projette (Volume 2, É 4.1 et 4.2). √2 est le traducteur exact de l'une à l'autre : mis au carré, il rend le 2 (É 4.4 et 4.5).

## 1.4 Leur modulo, nommé et mesuré

Le corpus n'emploie pas le modulo. Il le nomme, il le date, et il mesure ce qu'il fait. Gauss, en 1801, écrit 9 ≡ 0 : le dernier terme d'un tour s'écrit 0 ([F], *Disquisitiones Arithmeticae* ; Volume 3, chapitre 22 ; dossier *Modulo*, v2.1). Le fichier `LeurModulo.lean` est le seul endroit du dépôt où cette opération est invoquée à propos des coordonnées, sous leur nom, comme l'objet critiqué.

**[Lean] (`LeurModulo.their_remainder`).** Ce qu'ils écrivent n % b est l'adresse, sauf quand l'adresse est la clôture : là, ils écrivent 0.

**[Lean] (`LeurModulo.their_quotient`).** Ce qu'ils écrivent n / b est le nombre de tours, sauf quand l'adresse est la clôture : là, ils comptent un tour de plus.

**[Lean] (`LeurModulo.the_closure_is_moved`, `LeurModulo.same_away_from_the_closure`).** Donc, à la clôture et seulement là, le 9 est sorti de l'adresse, compté comme un tour, et un 0 est posé à sa place. Partout ailleurs les deux écritures sont les mêmes.

**[Lean] (`LeurModulo.zero_hides_the_closure`).** Par leur seul n % 9, le 9, le 18 et « rien » s'écrivent tous 0. L'adresse et les tours les distinguent : 9 et 18 ont l'adresse 9 et un nombre de tours différent.

Il faut lire ces lignes pour ce qu'elles disent, et pas plus. Tant qu'on garde les deux nombres qu'ils écrivent, n / b et n % b, rien n'est perdu : ce sont les deux coordonnées, avec la clôture déplacée d'une case. Le nom donné à la clôture, 0 ou 9, ne retire rien à lui seul. La perte commence quand on ne garde que l'étiquette n % b et qu'on jette n / b : c'est cela, leur modulo, par définition. Ce qui est jeté alors, ce sont les tours, tous les tours (section 5.2).

**[Lean] (`Birch10.centre_empty_nine_kept`, `Birch10.centre_occupied_under_modulo`).** Deux miroirs, à ne pas confondre. Sur les nombres, le miroir x ↦ 9 − x ne fixe aucun entier : le milieu des quatre paires est 4,5. Sur les étiquettes, munies de l'addition, l'inverse d'une étiquette fixe exactement une étiquette : celle de la clôture, qu'on l'écrive 0 ou 9. Les deux lignes sont vraies ensemble, et elles ne parlent pas du même miroir. Dans le corpus, le 9 est à part pour cette raison : il ferme sur lui-même, et il forme avec le centre vide la cinquième paire.

L'auteur le dit ainsi (6 décembre 2026) : « On n'a jamais besoin du modulo, jamais, pour rien, sauf pour cacher ; et moi je n'ai rien à cacher, tout à partager. » La cryptographie le confirme de son côté : ce que la lecture sur un corps fini oublie est précisément ce qu'elle vend comme irréversible (section 5.2).

## 1.5 Les trois formules du chaos

La base du corpus comprend enfin les trois formules qui disent ce que coûte une donnée jetée, quand on la porte dans une chaîne de relations (Volume 0, *Le Seuil*, 2.1, §0 ; *Le Chaos Fabriqué*) [Corpus] :

- formule I, de Stevin : une imprécision ε₀ portée par une multiplication par 3 devient ε₀ × 3ⁿ après n pas ;
- formule II, de Gauss : un rang jeté, porté par un doublement, devient ε₀ × 2ⁿ ;
- formule III, hybride : ε₀ × fⁿ, avec le seuil que le Volume 0 donne à cette adresse.

Ce mémoire n'emploie pas ces formules dans sa chaîne ; il les rappelle parce que le geste qu'il examine est celui de la formule II : un rang jeté.

# 2. Leur énoncé

**[F].** Une courbe elliptique E sur les rationnels a un groupe de points rationnels de la forme ℤʳ × T (Mordell, 1922) : r directions libres, et une partie finie T, qui se ferme, de seize éléments au plus (Mazur, 1977). Le nombre r est le rang.

**[F].** Pour chaque premier p où la courbe se lit bien, on compte les points de la courbe dont les coordonnées sont lues sur le corps à p éléments, le point à l'infini compris. Ce compte se note N~p~, et l'on pose a~p~ = p + 1 − N~p~. Hasse (1933) : a~p~² ≤ 4p.

**[F].** La fonction L(E, s) est le produit, sur les premiers p, des facteurs (1 − a~p~ p⁻ˢ + p¹⁻²ˢ)⁻¹. Ce produit ne converge que pour Re s > 3/2. La valeur en s = 1 n'existe que par le prolongement (Wiles, 1995 ; Breuil, Conrad, Diamond et Taylor, 2001). La fonction complétée Λ vérifie alors Λ(2 − s) = ε Λ(s), avec ε = +1 ou ε = −1 : c'est leur signe.

**[F].** La conjecture de Birch et Swinnerton-Dyer (années 1960 ; retenue par le Clay Mathematics Institute en 2000) dit que le rang r égale l'ordre du zéro de L(E, s) en s = 1. Elle est établie quand cet ordre vaut 0 ou 1 (Gross et Zagier, 1986 ; Kolyvagin, 1989).

Leur question porte donc sur un point, s = 1, où leur produit n'est pas défini.

# 3. Quel objet porte le rang ?

Avant de suivre la chaîne, il faut savoir de quel objet on parle à chaque pas. Un énoncé sur un compte de points n'est pas un énoncé sur un point qui tourne, et aucun des deux n'est un énoncé sur un prolongement.

| Objet | Où il vit | Ce qu'on y lit |
|---|---|---|
| Le point rationnel | le groupe des points de la courbe sur les rationnels | s'il ferme (il revient au départ) ou s'il tourne (il ne revient jamais) |
| Le rang | le même groupe | le nombre de cercles indépendants qui ne ferment pas |
| Le compte N~p~ | la courbe lue sur le corps à p éléments | un nombre fini d'adresses |
| Le produit des points | Re s > 3/2 | un produit de facteurs, un par premier |
| Le prolongement | tout le plan, dont s = 1 | une fonction, son miroir, son signe |

**[Lean] (`Birch9.turns_iff_never_closes`, `Birch9.independent_circles_turn`).** Un point tourne quand aucun nombre de pas ne le ramène au départ. Et r points indépendants sont r cercles qui ne ferment pas.

Le rang appartient donc au cercle. Il se dit sans la courbe : avec la seule loi d'addition des points. L'auteur (5 décembre 2026) : « Rien ne s'accroche à une courbe : la courbe est le défaut. »

Leur question demande de lire la ligne 2 du tableau sur la ligne 5. Les sections qui suivent regardent ce qui passe, et ce qui ne passe pas, de l'une à l'autre.

# 4. Ce qui existe, compilé

## 4.1 Le compte n'est jamais nul

**[Lean] (`Birch3.euler_factor_at_centre`).** En s = 1, le facteur intérieur du produit vaut exactement N~p~ / p : le compte des points, lu à son adresse.

**[Lean] (`Birch3.hasse_gives_points`).** Sous la borne de Hasse, N~p~ = p + 1 − a~p~ est strictement plus grand que 0, pour tout p ≥ 2.

**[Lean] (`Birch3.every_finite_product_positive`).** Tout produit fini de facteurs au centre est strictement plus grand que 0. Aucune partie finie de leur produit ne peut s'annuler en s = 1.

*La preuve, à la main.* En s = 1, p⁻ˢ vaut 1/p et p¹⁻²ˢ vaut 1/p ; le facteur intérieur est donc (p + 1 − a~p~) / p. Si le compte n'était pas plus grand que 0, on aurait a~p~ ≥ p + 1, d'où a~p~² ≥ (p + 1)² = 4p + (p − 1)², ce qui dépasse 4p, contre la borne de Hasse.

Ce qui existe au centre, ce sont des comptes, tous pleins. Le zéro que leur énoncé y compte ne vient d'aucun d'eux.

## 4.2 Le point entre avec son inverse

**[Lean] (`Birch7.inverse_reads_backwards`).** Dans tout groupe, pour un point dont le tour ferme en n pas, le k-ième pas de l'inverse est le (n − k)-ième pas du point. La ligne de l'inverse est la ligne du point lue à l'envers.

C'est la loi du cercle du 9, écrite pour un cercle de n pas. L'auteur (5 décembre 2026) : « Ils sont intriqués. Pas d'inverse, pas de tension. »

**[Lean] (`Birch7.odd_circle_centre_empty`, `Birch7.even_circle_centre_occupied`).** Sur un cercle d'un nombre impair de pas, aucun pas n'est son propre inverse, sauf la clôture : le centre est vide. Sur un cercle d'un nombre pair de pas, le demi-tour est son propre inverse : le centre est occupé.

**[Lean] (`Birch7.enters_as_a_block`).** Une lecture qui garde la loi d'addition envoie le k-ième pas du point sur le k-ième pas de son image, et l'inverse sur l'inverse. Le point n'entre jamais seul dans un compte.

## 4.3 Sur leur propre courbe

Les énoncés qui précèdent valent dans tout groupe. Ceux-ci sont lus sur la courbe de Weierstrass de Mathlib et sur son groupe de points : leur objet, leur définition.

**[Lean] (`Birch7Curve.inverse_reads_backwards_on_the_curve`, `Birch7Curve.turn_divides_the_count_on_the_curve`).** Sur la courbe, la ligne de l'inverse est la ligne du point lue à l'envers ; et, quand le compte des points est fini, comme sur le corps à p éléments, la longueur du tour d'un point divise ce compte. (Sur un corps sans fin, Lean donne 0 au compte et l'énoncé ne dit rien : l'assemblage de l'étape 19 demande donc un compte fini.)

**[Lean] (`Birch7Curve.descent_by_inverses`, `Birch7Curve.centre_between_addresses`).** Sur une courbe y² + y = x³ + …, l'inverse du point de hauteur y a la hauteur −1 − y, dans leur écriture. Aucune hauteur entière n'est sa propre inverse : le centre de chaque paire tombe entre deux adresses voisines, sur aucune.

Ce dernier miroir a la formule du miroir du lien du mémoire Yang-Mills (étapes 26 et 30). Il tient à l'écriture y² + y : dans l'écriture y² = x³ + …, celle de la courbe du triangle 3-4-5, l'inverse est y ↦ −y, et il fixe la hauteur 0, où sont justement les points qui ferment en deux pas (`Birch7.even_circle_centre_occupied`). La section 7 y revient.

## 4.4 La spirale 1-9-1

**[Lean] (`Birch13.one_nine_one`, `Birch13.never_the_one_below`, `Birch13.half_opening`).** Après le 9 d'un tour vient le 1 du tour suivant. Ce 1 n'est jamais le 1 du tour d'en dessous : la spirale ne ferme pas. Et entre le 9 d'un tour et le 1 du suivant il n'y a aucun nombre : le milieu tombe sur un demi. L'ouverture est d'un demi, à chaque tour.

L'auteur (5 décembre 2026) : « Le 1-9-1, c'est une spirale qui garde une demi-ouverture entre le 9 et le 10. »

Voilà ce qui existe : des comptes pleins, des points qui vont par paires, un rang qui compte des cercles ouverts, et une spirale qui monte sans se refermer.

# 5. Les gestes de la lecture

Cette section nomme, un par un, les gestes par lesquels ce passage devient autre chose. Chacun est compilé.

## 5.1 La clôture sortie de l'adresse, les tours jetés

C'est le geste de la section 1.4, et il est le premier. À la clôture, leur écriture pose 0 et compte un tour de plus (`LeurModulo.the_closure_is_moved`) ; puis leur modulo ne garde que l'étiquette, et les tours sont jetés.

**[Lean] (`Birch10.aligned_not_closed`, `Birch10.equal_only_when_same`).** Sur les nombres, le 9 gardé, k × (9 − m) et (9 − k) × m ont la même adresse et diffèrent de 9 × (k − m) : même place, tours différents. Ils ne sont le même nombre que si k = m.

Aligné n'est pas fermé. Deux marches l'une au-dessus de l'autre dans l'escalier sont à la même place sur le plan de l'étage ; ce ne sont pas la même marche. L'auteur (5 décembre 2026) : « Le modulo ne ferme pas le cercle. Il crée le décalage de rang. »

## 5.2 L'étiquette revient, le point non

**[Lean] (`Birch11.label_returns_point_does_not`).** Soit un point qui tourne, lu par une lecture qui garde la loi d'addition et ne donne qu'un nombre fini d'étiquettes, comme la lecture d'une courbe sur le corps à p éléments. Alors, après un certain nombre de pas, l'étiquette est revenue au départ ; le point, lui, n'y est pas.

**[Lean] (`Birch11.same_label_turns_apart`).** Les pas k et k + n × t ont la même étiquette, et ce sont des points différents, pour tout t plus grand que 0. La lecture oublie t : elle oublie les tours.

**[Lean] (`Birch11.labels_divide_the_count`).** Le nombre de pas de ce retour divise le compte des étiquettes : n~p~ divise N~p~.

C'est le cœur du mémoire. Le rang compte les cercles indépendants qui ne ferment pas (section 3), et un cercle qui ne ferme pas se reconnaît à ses tours : on peut y avancer autant qu'on veut sans revenir. Chaque facteur de leur produit est fait d'un compte d'étiquettes. Et l'étiquette, c'est ce qu'on garde d'un point quand on a retiré ses tours.

C'est aussi, mot pour mot, ce que la cryptographie à courbe elliptique vend comme irréversible : retrouver le nombre de pas à partir de l'étiquette. L'oubli est réel, et il a un prix de marché.

## 5.3 Le point qui ferme et le point qui tourne reçoivent la même adresse

**[Lean] (`Birch5.turning_point`, `Birch5.closed_point`, `Birch5.modulo_five_confuses`).** Sur la courbe y² = x³ − 36x, la courbe du triangle 3-4-5, le point (−6, 0), dans leur écriture, ferme en deux pas, et le point (294, 5040) tourne. Lus au premier 5, les deux reçoivent la même adresse.

**[Lean] (`Birch21.triangle_on_the_curve`, `Birch21.double_of_the_triangle`, `Birch21.the_turning_point_is_two_triangles_and_a_closing_point`).** Le triangle 3-4-5 est lui-même un point de la courbe, G = (12, 36). Son double est le point d'abscisse 25/4. Et le point (294, 5040) est ce double, plus le point qui ferme (6, 0).

**[Lean] (`Birch21.not_a_whole_point`, `Birch21.criterion_of_the_height`) et [F].** Le 4 ne mesure pas 25 : l'abscisse du double de G n'est pas un nombre entier. Et le carré de la hauteur 5040 dépasse 4 × 36³ : il ne le mesure pas. Par le théorème de Lutz et Nagell (1935 et 1937, [F], déjà su), un point qui ferme a des coordonnées entières, ses multiples aussi, et le carré de sa hauteur mesure 4 × 36³. Donc G tourne, et (294, 5040) tourne.

**[Lean] (`Birch21.confused_at_five_and_at_seven`, `Birch21.distinguished_at_eleven`).** La confusion n'est pas propre au 5. Lu en 7, le point (294, 5040) reçoit l'étiquette du point qui ferme (0, 0), puisque 7 mesure 294 et 5040. Lu en 11, il n'est plus confondu : sa hauteur a l'adresse 2. **[F]** : passé un nombre fini de premiers, la lecture ne confond plus un point qui tourne avec un point qui ferme ; les points qui ferment gardent des étiquettes distinctes à tout bon premier. Ce que la lecture ne rend à aucun premier, c'est le nombre de pas (section 5.2).

La lecture qui fabrique le facteur en 5 ne distingue pas le cercle fermé du cercle ouvert. Or le rang est exactement cette distinction.

On peut le voir agir, coordonnée en main. L'étiquette commune ferme en deux pas. Faisons donc ces deux pas sur la courbe elle-même.

**[Lean] (`Birch20.tangent`, `Birch20.abscissa_of_the_double`, `Birch20.height_of_the_double`, `Birch20.double_is_on_the_curve`).** La tangente à la courbe au point (294, 5040) a pour pente 3601/140. Le double de ce point, par la construction classique de la tangente ([F]), est le point d'abscisse (1201/140)² et de hauteur 1726556399/140³ ; et ce point est bien sur la courbe y² = x³ − 36x.

**[Lean] (`Birch20.five_measures_the_denominator`, `Birch20.the_point_is_still_there`).** Le 5 mesure le dénominateur 140, et il ne mesure pas le numérateur 1201. Lu en 5, ce point n'a donc aucune adresse finie : la lecture l'envoie sur le point qui ferme la courbe. Sur la courbe rationnelle, il est toujours là, avec son abscisse, qui n'est pas celle du départ.

| Après deux pas | Depuis (−6, 0) | Depuis (294, 5040) |
|---|---|---|
| sur la courbe lue en 5 | retour au départ | retour au départ |
| sur la courbe rationnelle | retour au départ | arrivée au point d'abscisse (1201/140)² |

Voilà, sur un nombre, ce que l'étape 11 établit en général : l'étiquette est revenue, le point non. Les comptes de l'étape 20 sont écrits en nombres entiers, dénominateurs chassés, sans leur modulo.

## 5.4 Le zéro du centre est mis par le signe

**[Lean] (`Birch1.mirror_fixes_re_one`, `Birch1.zero_calls_its_mirror`).** Leur miroir s ↦ 2 − s garde la partie réelle exactement sur la droite Re s = 1. Un zéro appelle son miroir, et le centre de chaque paire est 1.

**[Lean] (`Birch1.forced_centre_zero`).** Si Λ(2 − s) = −Λ(s), alors Λ(1) = 0. Cela vaut pour toute fonction Λ qui a ce miroir : l'énoncé ne fait intervenir ni la courbe, ni un seul de ses points, ni un seul facteur.

*La preuve, à la main.* En s = 1, le miroir donne Λ(1) = −Λ(1). Un nombre égal à son opposé est 0.

**[Lean] (`Birch1.no_forced_zero_plus`).** Avec le signe +1, rien n'est forcé au centre.

**[Lean] (`Birch5.minus_erases_even`, `Birch5.plus_erases_odd`).** Écrivons Λ autour du centre, coefficient par coefficient. Avec le signe −1, le miroir efface tous les coefficients de rang pair ; avec le signe +1, tous ceux de rang impair. Le miroir fixe la parité de l'ordre au centre, et rien de plus, quelle que soit la courbe.

**[Lean] (`Birch3.the_centre_zero_is_the_sign`).** Les deux faits tiennent ensemble : le zéro du centre est posé par le signe, pendant que tout produit fini de facteurs au centre est strictement plus grand que 0.

Quand le signe est +1 et que le zéro est là quand même, comme sur la courbe 389.a1 (rang 2, [F]), il vient d'une annulation à l'intérieur de la série du prolongement, et non d'un facteur du produit des points ([F] : formule classique de la valeur centrale).

**[F], déjà su.** Le signe n'est pas un nombre posé du dehors : il est le produit de signes locaux, un par place, attachés à la courbe. Et il porte une information arithmétique : la parité qu'il fixe est celle d'un rang mesuré sur la courbe elle-même, le corang de Selmer (T. et V. Dokchitser, 2010). L'énoncé compilé plus haut dit une chose plus étroite, et elle reste : une fois le signe donné, le zéro du centre en découle sans qu'un seul facteur soit regardé.

## 5.5 Leur centre est le centre vide, rapporté à leur échelle

**[Lean] (`Birch5.mirror_is_nine_minus`).** Rapporté à l'échelle 9/2, leur miroir s ↦ 2 − s est exactement x ↦ 9 − x, le miroir du cadastre ; et leur centre s = 1 tombe sur 4,5.

**[Lean] (`Birch1.shift_by_half`).** Le miroir de Birch est celui de Riemann décalé d'un demi.

Ils lisent donc leur zéro au seul endroit que la grille tient pour vide. C'est le siège du mémoire Yang-Mills : un point posé par leur définition, depuis lequel tout est lu.

## 5.6 Deux objets sous un seul nom

**[F].** Goldfeld (« Sur les produits partiels eulériens attachés aux courbes elliptiques », 1982) démontre un énoncé conditionnel : si le produit partiel des points se comporte comme leur conjecture d'origine le demande, alors la constante porte un facteur √2 que personne n'attendait. Conrad (*Partial Euler Products on the Critical Line*, 2005) en donne l'origine : les termes en p², les carrés des premiers, que le produit partiel porte au centre et que la série ne porte pas.

De là, sans avoir à savoir si la condition de Goldfeld est vraie : ou bien le produit des points ne converge pas au centre, et il n'y atteint pas L(E, 1) ; ou bien il converge, et sa valeur est séparée de L(E, 1) par √2. Dans les deux branches, ce que leur énoncé appelle L(E, 1) n'est pas la valeur du produit des points. C'est la marque M1, écrite par leur propre analyse.

**[Corpus].** Ce √2 est le rapport des deux cercles de la figure (section 1.3) : la racine d'un doublement produit par un carré. Le rapprochement est de l'auteur ; Goldfeld ne le fait pas, et Conrad nomme le facteur « inattendu ». L'auteur (5 décembre 2026) : le facteur √2 de Goldfeld est le rapport R/r des deux cercles ; les deux objets « coïncident parfaitement ».

**[F], déjà su.** Conrad montre aussi où ce facteur n'apparaît pas : ailleurs sur la droite, hors du centre ; et pour les courbes à multiplication complexe quand le produit est pris sur les premiers du corps quadratique. Pour les caractères quadratiques, il passe de l'autre côté de la fraction. Le √2 est donc attaché au centre et aux carrés des premiers, là où une lecture se replie sur elle-même ; le rapprochement avec la figure est à lire dans cette limite.

# 6. La paire

La symétrie existe, et elle est exacte. Elle est par paire.

Une courbe a un miroir, sa tordue. Aux premiers où ce miroir retourne le signe, les deux comptes sont N = p + 1 − a et N′ = p + 1 + a ([F], classique ; la construction de la tordue et ses comptes ne sont pas dans Mathlib, et ne sont pas compilés ici). Le compte à vide est p + 1 : les p adresses et le point qui ferme la courbe.

**[Lean] (`Birch17.chiral_pair_sums_to_centre`, `Birch17.ecarts_are_opposite`).** Les deux comptes somment à deux fois le compte à vide, et leurs deux écarts sont opposés.

**[Lean] (`Birch18.centre_on_neither_side`, `Birch18.sides_equal_iff`, `Birch18.mirror_has_no_fixed_side`).** Quand l'écart n'est pas nul, aucun des deux côtés n'est assis sur le centre p + 1 ; les deux côtés ne sont le même nombre que si l'écart est nul ; et le miroir des comptes ne fixe que le centre lui-même.

**[Lean] (`Birch18.one_side_gives_the_other`, `Birch18.ecart_fixed_by_one_side`).** Sur les comptes, un côté donne l'autre : N′ = 2 (p + 1) − N. La paire est une seule donnée.

C'est la loi des quatre paires, 1 et 8, 2 et 7, 3 et 6, 4 et 5, portée sur les comptes : deux côtés, un centre vide entre eux, et l'un qui se lit sur l'autre.

**[Corpus] (l'auteur, 5 décembre 2026).** « La raison est chirale. » La chiralité de l'auteur vit à l'étage du rang : le rang d'une courbe et le rang de sa tordue sont deux nombres que les comptes d'un seul côté, pris en nombre fini, ne fixent pas. Cet énoncé-là n'est pas compilé ici ; il est cité comme la thèse de l'auteur, et il est dit où il vit.

**[F], déjà su.** La science reçue a un nom pour l'écart entre ce qui se lit place par place et ce qui existe sur les rationnels : le groupe de Tate et Shafarevich. On ne sait pas établir qu'il est fini dès le rang 2, et c'est pour cela qu'aucun procédé garanti ne calcule le rang de toute courbe. Le corpus ne le revendique pas ; il le relie : c'est, dans leur langue, la mesure de ce que les lectures locales ne rendent pas.

# 7. Le raccord avec Yang-Mills : la courbe est le gap

**[Corpus] (l'auteur, 6 décembre 2026).** « La courbe elliptique est le gap de Yang-Mills, dans Birch. »

Le tableau qui suit met face à face les pièces des deux mémoires. À gauche, les étapes du mémoire *Yang-Mills, la torsion et le gap* (v1.0, 3 décembre 2026). À droite, les étapes de celui-ci. Chaque ligne de droite est compilée ici. Chaque ligne de gauche est donnée d'après la concordance des preuves du mémoire Yang-Mills v1.0, où elle est compilée. Le rapprochement d'une colonne à l'autre est la lecture de l'auteur.

| Le geste | Yang-Mills | Birch et Swinnerton-Dyer |
|---|---|---|
| Deux coordonnées, écriture unique | `helice_unique` (étape 27) | `Adresse.helix_unique` |
| Le 9 écrit 0 | `neuf_ecrit_zero` (étape 25) | `LeurModulo.the_closure_is_moved` |
| Le miroir sans adresse fixe (dans l'écriture y² + y) | `raccord_lien` (étape 26), r ↦ −1 − r | `Birch7Curve.descent_by_inverses`, y ↦ −1 − y |
| La lecture qui jette le tour | `wilson_est_un_carre`, `fibre_infinie_wilson` (étapes 22 et 27) | `Birch11.same_label_turns_apart` |
| Le zéro lu depuis un siège posé | `gap_lu_depuis_le_siege`, `mesure_vide_eq_dirac` (étapes 30 et 31) | `Birch1.forced_centre_zero`, `Birch5.mirror_is_nine_minus` |
| Le trou qui dépend du domaine | `rien_entre` et son complément (étape 29) | `Birch5.modulo_five_confuses` |
| Ce qui existe : un pas d'une unité, sans centre entier | `goulot` (étapes 16 et 17) | `Birch10.centre_empty_nine_kept`, `Birch13.half_opening` |
| L'assemblage | `le_gap_n_a_jamais_existe` (étape 28) | `la_courbe_est_le_gap` (étape 19) |

La troisième ligne demande une précision. Dans le dépôt de Yang-Mills, la coupe du lien a pour formule r ↦ −1 − r : elle échange les sites deux à deux et n'en fixe aucun. Sur une courbe écrite y² + y = x³ + …, la loi d'inversion des points a la même formule, y ↦ −1 − y. Mais cette formule tient à l'écriture choisie : la même courbe, écrite y² = x³ + …, a pour inversion y ↦ −y, qui fixe la hauteur 0 (pour 389.a1, c'est l'écriture Y² = X³ − 3024 X + 46224, [F]). Le rapprochement vaut donc comme une rencontre de deux écritures, non comme une propriété de la courbe. Ce qui ne dépend pas de l'écriture, c'est la loi elle-même : le point entre avec son inverse (étape 7), et les seuls points qui sont leur propre inverse sont ceux qui ferment en deux pas.

**[Corpus].** Voici la thèse, dite une fois. Dans Yang-Mills, ce qui existe est une torsion à chaque tour et un pas d'une unité au goulot, entre les adresses 4 et 5, sans centre entier ; lu par un carré qui jette le tour, depuis un siège posé au 0, ce passage devient un trou dans le spectre, et l'on demande de prouver le trou. Dans Birch, ce qui existe est un cercle qui ne ferme pas ; lu premier par premier par une écriture qui jette les tours, puis prolongé jusqu'à un centre posé par leur miroir, ce passage devient une courbe-vague qui s'annule au centre, et l'on demande de compter les annulations. L'auteur (5 décembre 2026) : « La courbe est un décalage qui refuse de fermer un cercle ; elle crée l'illusion de ce qu'on appelle une onde depuis plus de cent ans. » Et : « La courbe est un artefact de modulo. » Le gap et la courbe sont le même objet : un passage, lu par un outil qui a jeté le tour.

# 8. Ce que l'étape 19 réunit

Le nom `la_courbe_est_le_gap` est celui de la thèse de l'auteur. Le type de sa conclusion, `Birch19.TheCurveIsTheGap`, s'ouvre en vingt-quatre champs. Chaque champ est un théorème déjà établi à sa propre étape. Ce que Lean certifie, c'est chaque champ, un par un, et rien de plus.

| Champ | Ce qu'il énonce | Origine |
|---|---|---|
| `two_coordinates` | tout nombre est 9 × tours + adresse, l'adresse de 1 à 9 | Adresse |
| `centre_empty` | le 9 gardé, le miroir ne fixe aucun nombre | étape 10 |
| `spiral_does_not_close` | le 1 du tour suivant n'est jamais le 1 d'en dessous | étape 13 |
| `count_never_zero` | sous Hasse, le compte n'est jamais nul | étape 3 |
| `no_finite_product_vanishes` | aucun produit fini ne s'annule au centre | étape 3 |
| `point_with_its_inverse` | la ligne de l'inverse est la ligne du point à l'envers | étape 7 |
| `on_their_own_curve` | sur leur courbe, quand le compte est fini, il n'est pas nul et le tour d'un point le divise | étape 7, courbe |
| `rank_is_open_circles` | des points indépendants sont des cercles qui ne ferment pas | étape 9 |
| `closure_moved` | à la clôture, ils écrivent 0 et comptent un tour de plus | LeurModulo |
| `centre_occupied` | sur leurs étiquettes, le miroir fixe le 0 | étape 10 |
| `aligned_not_closed` | même adresse, tours différents | étape 10 |
| `label_returns_point_does_not` | l'étiquette revient, le point non | étape 11 |
| `reading_forgets_the_turns` | même étiquette à t tours d'écart | étape 11 |
| `closed_and_turning_confused` | lus en 5, le point qui ferme et celui qui tourne ont la même adresse | étape 5 |
| `closing_point_on_the_curve` | (−6, 0) est sur la courbe du triangle, sans hauteur | étape 5 |
| `turning_point_on_the_curve` | (294, 5040) est sur la même courbe, avec une hauteur | étape 5 |
| `two_steps_on_the_curve` | deux pas depuis (294, 5040) mènent à un point de la courbe, d'abscisse (1201/140)² | étape 20 |
| `height_criterion` | le carré de la hauteur 5040 dépasse 4 × 36³ | étape 21 |
| `zero_by_the_sign` | avec le signe −1, le zéro du centre est mis par le signe | étape 1 |
| `plus_forces_nothing` | avec le signe +1, rien n'est forcé | étape 1 |
| `their_mirror_is_nine_minus` | leur miroir est 9 − x, leur centre est 4,5 | étape 5 |
| `pair_sums_to_centre` | la paire somme à deux fois le compte à vide | étape 17 |
| `one_side_gives_the_other` | sur les comptes, un côté donne l'autre | étape 18 |
| `link_mirror_no_fixed_address` | dans l'écriture y² + y, le miroir des hauteurs n'a aucune adresse fixe | étape 7, courbe |

Aucun de ces champs n'énonce que le rang égale l'ordre du zéro. Aucun n'énonce le contraire. Le fichier le dit dans son en-tête, et la section 9 dit pourquoi ce n'est pas un manque.

# 9. Pourquoi la question n'est pas laissée ouverte

La section 0.3 exige quatre choses pour rendre une question non avenue. Les voici.

## 9.1 La donnée manquante, nommée

Ce sont **les tours**. Le rang est un nombre de cercles qui ne ferment pas (section 3). Chaque facteur de leur fonction est fait d'un compte d'étiquettes, dont les tours ont été retirés avant le compte (section 5.2). L'objet à gauche de leur égalité est fait de tours ; l'objet à droite est bâti sur des lectures qui n'en contiennent plus.

## 9.2 Le geste, daté

**1801.** L'écriture où le dernier terme d'un tour s'écrit 0 garde l'adresse, sort la clôture de l'adresse et pose un 0 à sa place (section 1.4). La lecture d'une courbe sur le corps à p éléments est ce geste, appliqué aux coordonnées d'un point. Euclide ne pouvait pas le faire : il n'a pas de 0.

## 9.3 Ce que la donnée rend

Gardés, les tours rendent ce que la lecture confond. Le point qui tourne et le point qui ferme, que la lecture en 5 met à la même adresse, ne sont plus confondus : l'un a un nombre de tours qui croît sans fin, l'autre revient (sections 5.2 et 5.3). L'écriture en deux coordonnées est unique (`Adresse.helix_unique`) : rien ne s'y superpose. Et le rang se lit là où il vit : sur les cercles, par la loi d'addition, sans passer par le centre de leur miroir.

## 9.4 La question ne se pose plus sous sa forme reçue

Sous sa forme reçue, la question demande : l'ordre du zéro de L(E, s) en s = 1 égale-t-il le rang ? Or, par ce qui précède :

- ce zéro n'est le zéro d'aucun facteur ni d'aucun produit fini de facteurs (section 4.1) ;
- il n'est pas davantage une valeur du produit des points, qui au centre ou bien n'existe pas, ou bien ne vaut pas L(E, 1) (section 5.6) ;
- il appartient au prolongement, dont le miroir fixe la parité et rien de plus (section 5.4) ;
- et les lectures sur lesquelles tout est bâti ont retiré les tours, par lesquels un cercle ouvert se distingue d'un cercle fermé (section 5.2).

**[Corpus].** La question demande donc à une construction de rendre, en un ordre de zéro, des tours que chacune de ses lectures a retirés. Elle interroge l'instrument et non l'objet. Elle est non avenue.

## 9.5 Le refus de jouer, et la charge

Dans leur cadre, conclure demanderait un énoncé sur l'ordre du zéro du prolongement. Ce mémoire ne joue pas ce jeu, parce que le jouer reviendrait à endosser l'instrument : il faudrait lire le rang au centre de leur miroir, sur une fonction faite d'étiquettes. Un compte peut faire tomber une lecture ; une règle du cadre ne peut pas faire tomber un compte.

La règle de méthode est celle du mémoire Yang-Mills (*Le gap n'a jamais existé*, §10.17) : une objection qui ne peut pas se dire par un nombre ou par une ligne de la grille ne se fait pas. Chaque étape de ce mémoire est un compte fini et compilé, que chacun peut refaire.

La charge est renvoyée. Celui qui tient que cette démonstration ne répond pas à la question doit montrer deux choses, dans ses propres termes. D'abord, que le zéro compté en s = 1 est une propriété des points de la courbe et non du prolongement et de son signe. Ensuite, que la lecture au centre de leur miroir rend le rang pour toute courbe.

Il faut dire ici ce qui est déjà su, parce que le corpus ne prend rien et ne cache rien. **[F].** Faltings (1983) a établi que la famille entière des comptes N~p~, prise pour presque tous les premiers, fixe la courbe à isogénie près, et donc son rang. La détermination existe : elle est globale, elle demande la famille entière, et aucune partie finie ne la donne. C'est, dans leur langue, ce que l'auteur tient depuis le 5 décembre 2026 : « du global on voit la détermination et on peut la reproduire, mais après coup ». Ce que Faltings n'établit pas, c'est la façon de lire ce rang ; et la lecture que leur énoncé propose, l'ordre d'un zéro au centre, est établie quand cet ordre vaut 0 ou 1, et pour une part des courbes que leurs propres travaux chiffrent à 66,48 % au moins (Bhargava, Skinner et Zhang, 2014, [F]). Pour le rang 2 et au-delà, elle ne l'est pour aucune famille. La charge porte donc sur cette lecture, non sur l'existence de la détermination.

## 9.6 Ce que ce mémoire n'énonce pas

Il faut le dire aussi nettement que ce qui précède, parce que la force d'une preuve tient à ce qu'elle ne prétend pas.

- Il n'énonce pas que le rang égale l'ordre du zéro. Aucun champ de l'étape 19 ne le dit.
- Il n'énonce pas que le rang diffère de l'ordre du zéro. Sur les courbes où les deux nombres sont connus, ils coïncident ([F]), et le mémoire ne le conteste pas.
- Il n'énonce aucune indépendance à l'égard des axiomes de la théorie des ensembles (section 0.2).
- Il ne construit pas leur fonction L ni son prolongement. Dans la révision de Mathlib épinglée par le dépôt, ni l'une ni l'autre n'existe. En amont, Mathlib définit depuis 2026 la série L d'une courbe (`WeierstrassCurve.LFunction`, `LSeries`) ; le prolongement n'y est pas. Leur hypothèse est nommée à l'étape 1 (`Birch1.TheirPlug`) et n'est remplie par rien.
- Il n'établit pas en Lean le théorème de Lutz et Nagell : les comptes de l'étape 21 sont compilés, le théorème est cité.
- La construction de la tordue, la borne de convergence du produit, les théorèmes de Mordell, de Mazur, de Hasse, de Goldfeld et de Conrad sont cités [F], non compilés.
- La thèse elle-même, « la courbe est le gap », et la conclusion « la question est non avenue » sont lues sous les axiomes du corpus. Elles reposent sur les énoncés [Lean] ; elles ne s'y substituent pas.

# 10. Objections prévues

**« Vous ne démontrez pas l'égalité du rang et de l'ordre. »** C'est exact, et c'est dit en 9.6. Le mémoire ne répond pas à la question dans son cadre ; il démontre ce que ce cadre a retiré avant de la poser. Ruffini et Abel n'ont pas donné la formule du degré cinq.

**« L'énoncé est arithmétique ; il n'est pas indépendant des axiomes. »** C'est exact (Shoenfield, 1961), et ce n'est pas l'argument (section 0.2).

**« Le prolongement est unique une fois la fonction fixée sur son domaine. »** L'unicité dit ce qui arrive une fois l'objet construit. La question posée ici porte sur ce que l'écriture a fait avant : chaque facteur est déjà une lecture qui a retiré les tours (section 5.2). Un prolongement unique transporte fidèlement ce que les lectures contiennent ; il ne rend pas ce qu'elles n'ont plus.

**« La lecture sur le corps à p éléments est un morphisme : elle ne perd rien d'essentiel, et la famille de tous les premiers détermine la fonction L. »** Elle garde la loi d'addition, c'est l'étape 7 (`enters_as_a_block`), et le mémoire l'emploie. Ce qu'elle ne garde pas, pour chaque premier, c'est le nombre de pas d'un point qui tourne (`same_label_turns_apart`). Que la famille entière de ces lectures fixe le rang est un théorème, et il est déjà su (Faltings, 1983 ; section 9.5). Que ce rang se lise comme l'ordre d'un zéro au centre de leur miroir est leur conjecture : c'est cela qui est à montrer, et la charge en est à ceux qui l'affirment.

**« La confusion en 5 est un accident d'un seul premier. »** Elle se reproduit en 7, où le point (294, 5040) reçoit l'étiquette du point qui ferme (0, 0) (`Birch21.confused_at_five_and_at_seven`). Elle cesse ensuite, et le mémoire le dit (section 5.3). L'exemple ne porte pas la démonstration : il la montre sur un nombre. Ce qui la porte est l'étape 11, qui vaut à tout premier.

**« Renommer l'élément neutre 9 plutôt que 0 ne change pas l'anneau. »** C'est exact, et `LeurModulo.their_remainder` le dit de l'autre côté : l'étiquette est l'adresse, la clôture écrite 0. L'objet du corpus n'est pas l'étiquette seule : c'est la paire, tours et adresse, que cet isomorphisme ne touche pas (section 1.4).

**« Le théorème de Goldfeld est conditionnel. »** Oui, et il est cité comme tel. L'argument de la section 5.6 n'a pas besoin que sa condition soit vraie : les deux branches donnent la même conclusion.

**« Le √2 de Goldfeld vient des carrés des premiers, pas de deux cercles. »** Il vient des carrés, c'est l'explication de Conrad. La figure est cette structure, tracée : un carré qui double, et sa racine qui sépare deux lectures. Le rapprochement est déclaré [Corpus].

**« Le signe ne force que la parité. »** C'est exact, et c'est la section 5.4. Au-delà de la parité, l'ordre est porté par le prolongement, sous le nom d'un autre objet.

**« Les énoncés compilés sont élémentaires. »** Ils sont courts, et chacun dit une chose. C'est leur enchaînement qui porte la démonstration, comme dans tout plan d'architecte : pièce par pièce, chaque pièce vérifiée. Aucune n'est donnée pour plus que ce que dit sa ligne.

**« L'écriture sans 0, c'est la division euclidienne. »** Euclide n'a pas de 0 (*Éléments*, VII, définition 2 ; VII.1 et VII.2). Quand b mesure n, la dernière adresse est b. L'écriture sans 0 est déjà connue sous le nom de numération bijective (Foster, 1947 ; Smullyan, 1961, [F]) ; le corpus ne la revendique pas, il la relie.


# 11. Concordance des preuves

Le nombre après le nom du fichier est la ligne de la déclaration dans le dépôt, branche `main`. Chaque entrée renvoie au terme de preuve complet, donné en annexe A.

| Fichier | Ligne | Déclaration Lean |
|---|---|---|
| `Adresse.lean` | 54 | `go_spec` |
| `Adresse.lean` | 72 | `go_zero` |
| `Adresse.lean` | 82 | `helix` |
| `Adresse.lean` | 91 | `address_bounds` |
| `Adresse.lean` | 96 | `helix_unique` |
| `Adresse.lean` | 111 | `address_of` |
| `Adresse.lean` | 116 | `turns_of` |
| `Adresse.lean` | 127 | `nine` |
| `Adresse.lean` | 132 | `closure_kept` |
| `Adresse.lean` | 143 | `computed` |
| `Adresse.lean` | 148 | `year_2026` |
| `Adresse.lean` | 152 | `never_zero` |
| `LeurModulo.lean` | 36 | `their_remainder` |
| `LeurModulo.lean` | 52 | `their_quotient` |
| `LeurModulo.lean` | 70 | `the_closure_is_moved` |
| `LeurModulo.lean` | 77 | `same_away_from_the_closure` |
| `LeurModulo.lean` | 84 | `nine_written_zero` |
| `LeurModulo.lean` | 90 | `zero_hides_the_closure` |
| `BirchStep1.lean` | 43 | `mirror_fixes_re_one` |
| `BirchStep1.lean` | 48 | `zero_calls_its_mirror` |
| `BirchStep1.lean` | 55 | `forced_centre_zero` |
| `BirchStep1.lean` | 62 | `no_forced_zero_plus` |
| `BirchStep1.lean` | 66 | `shift_by_half` |
| `BirchStep1.lean` | 70 | `centre_is_half` |
| `BirchStep1.lean` | 80 | `plug_gives_pairs_and_centre` |
| `BirchStep3.lean` | 42 | `euler_factor_at_centre` |
| `BirchStep3.lean` | 48 | `hasse_gives_points` |
| `BirchStep3.lean` | 57 | `centre_factor_positive` |
| `BirchStep3.lean` | 64 | `every_finite_product_positive` |
| `BirchStep3.lean` | 70 | `half_gap` |
| `BirchStep3.lean` | 74 | `the_centre_zero_is_the_sign` |
| `BirchStep5.lean` | 31 | `mirror_is_nine_minus` |
| `BirchStep5.lean` | 36 | `four_pairs` |
| `BirchStep5.lean` | 41 | `minus_erases_even` |
| `BirchStep5.lean` | 49 | `plus_erases_odd` |
| `BirchStep5.lean` | 57 | `turning_point` |
| `BirchStep5.lean` | 60 | `closed_point` |
| `BirchStep5.lean` | 63 | `modulo_five_confuses` |
| `BirchStep7.lean` | 41 | `step_of_inverse` |
| `BirchStep7.lean` | 47 | `inverse_reads_backwards` |
| `BirchStep7.lean` | 55 | `nine_is_the_first_case` |
| `BirchStep7.lean` | 58 | `even_steps_close` |
| `BirchStep7.lean` | 66 | `odd_circle_centre_empty` |
| `BirchStep7.lean` | 73 | `even_circle_centre_occupied` |
| `BirchStep7.lean` | 80 | `enters_as_a_block` |
| `BirchStep7.lean` | 85 | `turn_divides_the_count` |
| `BirchStep7.lean` | 90 | `closed_turn_divides` |
| `BirchStep7Curve.lean` | 33 | `descent_by_inverses` |
| `BirchStep7Curve.lean` | 41 | `centre_between_addresses` |
| `BirchStep7Curve.lean` | 46 | `inverse_reads_backwards_on_the_curve` |
| `BirchStep7Curve.lean` | 51 | `turn_divides_the_count_on_the_curve` |
| `BirchStep9.lean` | 40 | `turns_iff_never_closes` |
| `BirchStep9.lean` | 44 | `modulo_closes_the_circle` |
| `BirchStep9.lean` | 49 | `inverse_turns_with_the_point` |
| `BirchStep9.lean` | 53 | `independent_circles_turn` |
| `BirchStep10.lean` | 34 | `aligned_not_closed` |
| `BirchStep10.lean` | 37 | `equal_only_when_same` |
| `BirchStep10.lean` | 47 | `walk_never_returns` |
| `BirchStep10.lean` | 50 | `labels_forget_turns` |
| `BirchStep10.lean` | 55 | `centre_empty_nine_kept` |
| `BirchStep10.lean` | 58 | `centre_occupied_under_modulo` |
| `BirchStep11.lean` | 37 | `label_returns_point_does_not` |
| `BirchStep11.lean` | 46 | `same_label_turns_apart` |
| `BirchStep11.lean` | 62 | `labels_divide_the_count` |
| `BirchStep11.lean` | 66 | `inverse_same_alignment` |
| `BirchStep13.lean` | 37 | `one_nine_one` |
| `BirchStep13.lean` | 40 | `never_the_one_below` |
| `BirchStep13.lean` | 43 | `same_proportion_every_turn` |
| `BirchStep13.lean` | 46 | `half_opening` |
| `BirchStep13.lean` | 49 | `half_of_the_closure` |
| `BirchStep13.lean` | 54 | `code_163_on_the_spiral` |
| `BirchStep17.lean` | 39 | `chiral_pair_sums_to_centre` |
| `BirchStep17.lean` | 42 | `ecarts_are_opposite` |
| `BirchStep17.lean` | 46 | `member_on_centre_iff` |
| `BirchStep17.lean` | 50 | `one_side_does_not_give_the_pair` |
| `BirchStep18.lean` | 34 | `one_side_gives_the_other` |
| `BirchStep18.lean` | 38 | `ecart_fixed_by_one_side` |
| `BirchStep18.lean` | 42 | `centre_on_neither_side` |
| `BirchStep18.lean` | 47 | `sides_equal_iff` |
| `BirchStep18.lean` | 51 | `mirror_has_no_fixed_side` |
| `BirchStep19.lean` | 124 | `the_curve_is_the_gap` |
| `BirchStep19.lean` | 161 | `la_courbe_est_le_gap` |
| `BirchStep20.lean` | 41 | `tangent` |
| `BirchStep20.lean` | 44 | `abscissa_of_the_double` |
| `BirchStep20.lean` | 47 | `height_of_the_double` |
| `BirchStep20.lean` | 51 | `double_is_on_the_curve` |
| `BirchStep20.lean` | 55 | `five_measures_the_denominator` |
| `BirchStep20.lean` | 59 | `the_point_is_still_there` |
| `BirchStep21.lean` | 41 | `triangle_on_the_curve` |
| `BirchStep21.lean` | 45 | `double_of_the_triangle` |
| `BirchStep21.lean` | 50 | `not_a_whole_point` |
| `BirchStep21.lean` | 55 | `the_turning_point_is_two_triangles_and_a_closing_point` |
| `BirchStep21.lean` | 60 | `criterion_of_the_height` |
| `BirchStep21.lean` | 63 | `confused_at_five_and_at_seven` |
| `BirchStep21.lean` | 68 | `distinguished_at_eleven` |

95 déclarations dans les seize fichiers de la chaîne.

# 12. Sources et vérification indépendante

## Corpus, dépôts et références

1. Clay Mathematics Institute. *The Birch and Swinnerton-Dyer Conjecture*, texte officiel du problème (A. Wiles).
2. B. Birch et H. P. F. Swinnerton-Dyer. « Notes on elliptic curves », I et II, *Journal für die reine und angewandte Mathematik*, 1963 et 1965.
3. L. J. Mordell (1922) ; H. Hasse (1933) ; É. Lutz (1937) et T. Nagell (1935) ; A. Néron (1965) ; B. Mazur (1977) ; G. Faltings (1983).
4. D. Goldfeld. « Sur les produits partiels eulériens attachés aux courbes elliptiques », *Comptes rendus de l'Académie des sciences*, 1982.
5. K. Conrad. « Partial Euler products on the critical line », *Canadian Journal of Mathematics*, 2005.
6. B. Gross et D. Zagier (1986) ; V. Kolyvagin (1989) ; A. Wiles (1995) ; C. Breuil, B. Conrad, F. Diamond et R. Taylor (2001) ; T. et V. Dokchitser (2010) ; M. Bhargava, C. Skinner et W. Zhang (2014).
7. K. Gödel (1931, 1940) ; G. Gentzen (1936) ; A. Tarski (1933) ; P. Cohen (1963) ; J. Shoenfield (1961) ; Y. Matiyasevich (1970).
8. Euclide, *Éléments*, livre VII. C. F. Gauss, *Disquisitiones Arithmeticae*, 1801.
9. Filipe Bastos. *Yang-Mills, la torsion et le gap : le gap n'a jamais existé*, corpus ARC, mémoire v1.0, 3 décembre 2026.
10. Filipe Bastos. Corpus ARC, Volumes 0 à 11 ; dossier *Modulo*, v2.1 ; *La Figure fondamentale*, v2.8 ; *La preuve par projection d'échelle*, v1.3. bastosfilipe.com.
11. Mathlib, bibliothèque mathématique de Lean 4, révision 81a5d257 : `WeierstrassCurve`, son groupe de points, `ZMod`.

## Reproduction

Dépôt `fbastos-spec/bastos-arc-chantiers`, branche `main`. Lean 4.32.0, Mathlib 81a5d257, sur la base épinglée `yang-mills-group/OpenAI-YM-20261028`, révision 3456e5e. Le script `verifier_riemann.py` compile chaque module dans l'ordre de ses imports et contrôle les axiomes de chaque déclaration. Journal du 6 décembre 2026 : « 79 modules compilés sur 79. Tout compile ; seuls propext, Classical.choice et Quot.sound sont utilisés. »

Les fichiers `Adresse.lean`, `LeurModulo.lean`, `BirchStep18.lean`, `BirchStep20.lean` et `BirchStep21.lean` n'importent pas Mathlib : ils se vérifient avec Lean seul, en quelques secondes.

*Modèle, questions, lectures et règles : Filipe Bastos. Scribe : Claude, sous la contradiction de l'auteur. Calculs, formulations et audits assistés par IA (ChatGPT, Gemini, DeepSeek, GLM), à sa demande.*

# Annexe A. Le code Lean de la chaîne

Les seize fichiers de la démonstration, tels qu'ils sont au dépôt (`fbastos-spec/bastos-arc-chantiers`, branche `main`, 6 décembre 2026). Les identifiants sont en anglais, avec l'alias français de l'assemblage.


## `figure/Adresse.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-!
# The address and the turns, without the modulo

The author (6 December 2026): « No modulo. We never need the modulo, never, for anything, except
to hide; and I have nothing to hide, everything to share. »

This file is the root of the corpus in Lean. It imports nothing: no Mathlib, no modulo, no
division, no 0 written in place of a closure. The address is found by the gesture of Euclid
(*Elements*, VII.1 and VII.2): take the closure away as long as more than the closure remains.
What is left is the address, from 1 to the closure, the closure kept as itself. The number of
times the closure was taken away is the number of turns.

For the closure 9: n = 9 × turns + address, the address from 1 to 9, the 9 kept as 9.

(a) `address`, `turns`: the two coordinates, for any closure b, by subtraction alone.
(b) `helix`: every number is b × turns + address.
(c) `address_bounds`: for a number n ≥ 1 and a closure b ≥ 1, the address is from 1 to b.
    It is never 0.
(d) `helix_unique`: two writings b × k + a with a from 1 to b of the same number are the same
    writing: same turns, same address.
(e) `address_of`, `turns_of`: the address of b × k + a is a, and its turns are k.
(f) `closure_kept`: the address of the closure is the closure: the address of 9 is 9, of 18 is 9,
    of 81 is 9; and ten is one turn and the address 1 (1-9-1).
(g) `computed`: the two coordinates are computed by the gesture itself, step by step: 28 on the
    circle of 8 is three turns and the address 4; 140 on the circle of 9 has the address 5.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Adresse

/-- The gesture, counted: at most `f` subtractions of the closure b. -/
def go (b : Nat) : Nat → Nat → Nat
  | 0, n => n
  | f + 1, n => if b < n then go b f (n - b) else n

/-- The number of subtractions made. -/
def goT (b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if b < n then goT b f (n - b) + 1 else 0

/-- (a) The address: take the closure b away as long as more than b remains. -/
def address (b n : Nat) : Nat := go b n n

/-- (a) The turns: the number of times the closure was taken away. -/
def turns (b n : Nat) : Nat := goT b n n

theorem go_spec (b : Nat) (hb : 0 < b) : ∀ (f n : Nat), n ≤ f →
    n = b * goT b f n + go b f n ∧ (0 < n → 1 ≤ go b f n ∧ go b f n ≤ b)
  | 0, n, h => by
      have h0 : n = 0 := by omega
      subst h0
      exact ⟨by simp [go, goT], fun h' => by omega⟩
  | f + 1, n, h => by
      by_cases hlt : b < n
      · have ih := go_spec b hb f (n - b) (by omega)
        have e1 : go b (f + 1) n = go b f (n - b) := by simp [go, hlt]
        have e2 : goT b (f + 1) n = goT b f (n - b) + 1 := by simp [goT, hlt]
        rw [e1, e2, Nat.mul_succ]
        exact ⟨by omega, fun _ => ih.2 (by omega)⟩
      · have e1 : go b (f + 1) n = n := by simp [go, hlt]
        have e2 : goT b (f + 1) n = 0 := by simp [goT, hlt]
        rw [e1, e2]
        exact ⟨by simp, fun h' => by omega⟩

theorem go_zero : ∀ (f n : Nat), go 0 f n = n
  | 0, n => by simp [go]
  | f + 1, n => by
      by_cases hlt : 0 < n
      · have ih := go_zero f (n - 0)
        simp [go, hlt]
        simpa using ih
      · simp [go, hlt]

/-- (b) Every number is b × turns + address. -/
theorem helix (b n : Nat) : n = b * turns b n + address b n := by
  by_cases hb : 0 < b
  · exact (go_spec b hb n n (Nat.le_refl n)).1
  · have h0 : b = 0 := by omega
    subst h0
    unfold address
    rw [go_zero, Nat.zero_mul, Nat.zero_add]

/-- (c) The address of a number n ≥ 1 is from 1 to the closure. It is never 0. -/
theorem address_bounds (b n : Nat) (hb : 0 < b) (hn : 0 < n) :
    1 ≤ address b n ∧ address b n ≤ b :=
  (go_spec b hb n n (Nat.le_refl n)).2 hn

/-- (d) Same number, same turns, same address. -/
theorem helix_unique (b k a k' a' : Nat) (ha : 1 ≤ a ∧ a ≤ b) (ha' : 1 ≤ a' ∧ a' ≤ b)
    (h : b * k + a = b * k' + a') : k = k' ∧ a = a' := by
  have key : ∀ (k k' a a' : Nat), 1 ≤ a → a ≤ b → 1 ≤ a' → a' ≤ b →
      b * k + a = b * k' + a' → ¬ k < k' := by
    intro k k' a a' h1 h2 h3 h4 e hlt
    have hm : b * (k + 1) ≤ b * k' := Nat.mul_le_mul_left b hlt
    rw [Nat.mul_succ] at hm
    omega
  have h1 : ¬ k < k' := key k k' a a' ha.1 ha.2 ha'.1 ha'.2 h
  have h2 : ¬ k' < k := key k' k a' a ha'.1 ha'.2 ha.1 ha.2 h.symm
  have hk : k = k' := by omega
  subst hk
  exact ⟨rfl, by omega⟩

/-- (e) The address of b × k + a is a. -/
theorem address_of (b k a : Nat) (ha : 1 ≤ a ∧ a ≤ b) : address b (b * k + a) = a :=
  ((helix_unique b _ _ k a (address_bounds b _ (by omega) (by omega)) ha
    (helix b (b * k + a)).symm).2)

/-- (e) The turns of b × k + a are k. -/
theorem turns_of (b k a : Nat) (ha : 1 ≤ a ∧ a ≤ b) : turns b (b * k + a) = k :=
  ((helix_unique b _ _ k a (address_bounds b _ (by omega) (by omega)) ha
    (helix b (b * k + a)).symm).1)

/-- The address on the circle of 9. -/
def addr (n : Nat) : Nat := address 9 n

/-- The turns on the circle of 9. -/
def tours (n : Nat) : Nat := turns 9 n

/-- n = 9 × turns + address, the address from 1 to 9. -/
theorem nine (n : Nat) (hn : 0 < n) : n = 9 * tours n + addr n ∧ 1 ≤ addr n ∧ addr n ≤ 9 :=
  ⟨helix 9 n, address_bounds 9 n (by omega) hn⟩

/-- (f) The closure is kept: the address of 9, of 18 and of 81 is 9, never 0; and ten is one
    turn and the address 1. -/
theorem closure_kept :
    addr 9 = 9 ∧ addr 18 = 9 ∧ addr 81 = 9 ∧ addr 10 = 1 ∧ tours 10 = 1 ∧ tours 9 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact address_of 9 0 9 (by omega)
  · exact address_of 9 1 9 (by omega)
  · exact address_of 9 8 9 (by omega)
  · exact address_of 9 1 1 (by omega)
  · exact turns_of 9 1 1 (by omega)
  · exact turns_of 9 0 9 (by omega)

/-- (g) The gesture computes: no table, no division, only the subtraction repeated. -/
theorem computed :
    address 8 28 = 4 ∧ turns 8 28 = 3 ∧ address 8 29 = 5 ∧ turns 8 29 = 3 ∧
    address 9 140 = 5 := by decide

/-- (g) 2026 is 225 turns of 9 and the address 1. -/
theorem year_2026 : address 9 2026 = 1 ∧ turns 9 2026 = 225 :=
  ⟨address_of 9 225 1 (by omega), turns_of 9 225 1 (by omega)⟩

/-- The address is never 0. -/
theorem never_zero (b n : Nat) (hb : 0 < b) (hn : 0 < n) : address b n ≠ 0 := by
  have := address_bounds b n hb hn
  omega

end Bastos.ARC.Adresse

#print axioms Bastos.ARC.Adresse.helix
#print axioms Bastos.ARC.Adresse.address_bounds
#print axioms Bastos.ARC.Adresse.helix_unique
#print axioms Bastos.ARC.Adresse.address_of
#print axioms Bastos.ARC.Adresse.turns_of
#print axioms Bastos.ARC.Adresse.nine
#print axioms Bastos.ARC.Adresse.closure_kept
#print axioms Bastos.ARC.Adresse.computed
#print axioms Bastos.ARC.Adresse.year_2026
#print axioms Bastos.ARC.Adresse.never_zero
```


## `figure/LeurModulo.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Adresse

/-!
# Their modulo, named and measured against the address

The corpus does not use the modulo (`Adresse.lean` is written without it). This file is the one
place where it appears, under their name, as the object that is criticised. It states exactly
what their two operations, `n % b` and `n / b`, do to the two coordinates of a number.

Write n = b × turns + address, the address from 1 to b, the closure b kept as b.

(a) `their_remainder`: their `n % b` is the address, except when the address is the closure:
    there they write 0.
(b) `their_quotient`: their `n / b` is the number of turns, except when the address is the
    closure: there they count one turn more.
(c) `the_closure_is_moved`: so, at the closure, the b is taken out of the address and counted
    as a turn, and 0 is written in its place. Everywhere else the two writings agree.
(d) `nine_written_zero`: for 9, 18 and 81 they write 0; the address is 9.
(e) `zero_hides_the_closure`: from their `n % 9` alone, the 9 and the 18 cannot be told apart,
    and neither can be told apart from « nothing »: all three are written 0. The address and
    the turns tell them apart.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.LeurModulo

open Bastos.ARC.Adresse

/-- (a) Their remainder is the address, with the closure written 0. -/
theorem their_remainder (b n : Nat) (hb : 0 < b) (hn : 0 < n) :
    n % b = if address b n = b then 0 else address b n := by
  have hx := helix b n
  have hbd := address_bounds b n hb hn
  by_cases h : address b n = b
  · rw [if_pos h]
    rw [h] at hx
    have e : n = b * (turns b n + 1) := by rw [Nat.mul_succ]; exact hx
    rw [e]
    exact Nat.mul_mod_right b _
  · rw [if_neg h]
    have hlt : address b n < b := by omega
    have e : n % b = (b * turns b n + address b n) % b := by rw [← hx]
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- (b) Their quotient is the turns, with one turn more at the closure. -/
theorem their_quotient (b n : Nat) (hb : 0 < b) (hn : 0 < n) :
    n / b = if address b n = b then turns b n + 1 else turns b n := by
  have hx := helix b n
  have hbd := address_bounds b n hb hn
  by_cases h : address b n = b
  · rw [if_pos h]
    rw [h] at hx
    have e : n = b * (turns b n + 1) := by rw [Nat.mul_succ]; exact hx
    have e2 : n / b = (b * (turns b n + 1)) / b := by rw [← e]
    rw [e2]
    exact Nat.mul_div_cancel_left _ hb
  · rw [if_neg h]
    have hlt : address b n < b := by omega
    have e : n / b = (b * turns b n + address b n) / b := by rw [← hx]
    rw [e, Nat.mul_add_div hb, Nat.div_eq_of_lt hlt]
    rfl

/-- (c) At the closure, the b leaves the address, is counted as a turn, and 0 is written. -/
theorem the_closure_is_moved (b n : Nat) (hb : 0 < b) (hn : 0 < n) (h : address b n = b) :
    n % b = 0 ∧ n / b = turns b n + 1 := by
  refine ⟨?_, ?_⟩
  · rw [their_remainder b n hb hn, if_pos h]
  · rw [their_quotient b n hb hn, if_pos h]

/-- (c) Away from the closure, the two writings agree. -/
theorem same_away_from_the_closure (b n : Nat) (hb : 0 < b) (hn : 0 < n) (h : address b n ≠ b) :
    n % b = address b n ∧ n / b = turns b n := by
  refine ⟨?_, ?_⟩
  · rw [their_remainder b n hb hn, if_neg h]
  · rw [their_quotient b n hb hn, if_neg h]

/-- (d) For 9, 18 and 81 they write 0; the address is 9. -/
theorem nine_written_zero :
    (9 % 9 = 0 ∧ 18 % 9 = 0 ∧ 81 % 9 = 0) ∧ (addr 9 = 9 ∧ addr 18 = 9 ∧ addr 81 = 9) :=
  ⟨by decide, closure_kept.1, closure_kept.2.1, closure_kept.2.2.1⟩

/-- (e) Their 0 hides the closure: 0, 9 and 18 have the same remainder; the 9 and the 18 have
    the address 9 and different turns. -/
theorem zero_hides_the_closure :
    (0 % 9 = 9 % 9 ∧ 9 % 9 = 18 % 9) ∧ (addr 9 = 9 ∧ addr 18 = 9 ∧ tours 9 ≠ tours 18) := by
  refine ⟨by decide, closure_kept.1, closure_kept.2.1, ?_⟩
  have h9 : tours 9 = 0 := turns_of 9 0 9 (by omega)
  have h18 : tours 18 = 1 := turns_of 9 1 9 (by omega)
  omega

end Bastos.ARC.LeurModulo

#print axioms Bastos.ARC.LeurModulo.their_remainder
#print axioms Bastos.ARC.LeurModulo.their_quotient
#print axioms Bastos.ARC.LeurModulo.the_closure_is_moved
#print axioms Bastos.ARC.LeurModulo.same_away_from_the_closure
#print axioms Bastos.ARC.LeurModulo.nine_written_zero
#print axioms Bastos.ARC.LeurModulo.zero_hides_the_closure
```


## `birch/BirchStep1.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 1 · Their mirror, their centre, and their plug

The author (4 December 2026): « Hodge and Birch are an inverted Riemann. »
Riemann asks that what the tool manufactures (the zeros) fall on the axis of its mirror.
Birch asks that what sits at the centre of its mirror (the zero at s = 1) be counted: its order
should be the rank of the curve.

Mathlib has Weierstrass curves and their group law, but not the L-function of an elliptic curve,
nor its continuation to s = 1. Their statement itself begins by assuming that continuation.
So, as for Riemann (step 36, « the plug »), we name their hypothesis without filling it, and we
prove what follows from the form of their mirror alone.

Their functional equation: the completed function Λ satisfies Λ(2 − s) = ε Λ(s), with ε = ±1
(the root number).

(a) `mirror_fixes_re_one`: the mirror s ↦ 2 − s fixes the real part exactly on Re s = 1.
(b) `zero_calls_its_mirror`: a zero of Λ calls its mirror; the centre of the pair is on Re s = 1.
(c) `forced_centre_zero`: when ε = −1, Λ vanishes at the centre s = 1, by the sign alone,
    before any point of the curve is counted.
(d) `shift_by_half`: Birch's mirror is Riemann's mirror shifted by one half:
    s ↦ 2 − s is t ↦ 1 − t read at s = t + 1/2. Birch's centre 1 is Riemann's centre ½ plus ½.
(e) `centre_is_half`: on the strip from 0 to 2, the centre 1 is the half; on the cadastre 1 to 8,
    the centre 4.5 over the closure 9 is the half.
(f) `TheirPlug`: their hypothesis, named as a definition and filled by nothing here.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Birch1

/-- Their mirror. -/
def mirror (s : ℂ) : ℂ := 2 - s

/-- (a) The mirror fixes the real part exactly on Re s = 1. -/
theorem mirror_fixes_re_one (s : ℂ) : (mirror s).re = s.re ↔ s.re = 1 := by
  have h : (mirror s).re = 2 - s.re := by simp [mirror]
  rw [h]; constructor <;> intro h' <;> linarith

/-- (b) A zero calls its mirror, for any nonzero sign ε. -/
theorem zero_calls_its_mirror (Λ : ℂ → ℂ) (ε : ℂ) (hε : ε ≠ 0)
    (hfe : ∀ s, Λ (2 - s) = ε * Λ s) (s : ℂ) :
    (Λ s = 0 ↔ Λ (mirror s) = 0) ∧ (s + mirror s) / 2 = 1 := by
  refine ⟨?_, by simp only [mirror]; ring⟩
  simp only [mirror, hfe s, mul_eq_zero, hε, false_or]

/-- (c) With root number −1, the centre is a zero by the sign alone. -/
theorem forced_centre_zero (Λ : ℂ → ℂ) (hfe : ∀ s, Λ (2 - s) = -Λ s) : Λ 1 = 0 := by
  have h := hfe 1
  norm_num at h
  linear_combination h / 2

/-- (c) With root number +1, nothing is forced at the centre: the constant function 1 satisfies
    the mirror and does not vanish there. -/
theorem no_forced_zero_plus : ∃ Λ : ℂ → ℂ, (∀ s, Λ (2 - s) = Λ s) ∧ Λ 1 ≠ 0 :=
  ⟨fun _ => 1, fun _ => rfl, one_ne_zero⟩

/-- (d) Birch's mirror is Riemann's mirror shifted by one half. -/
theorem shift_by_half (t : ℂ) : mirror (t + 1 / 2) = (1 - t) + 1 / 2 := by
  simp [mirror]; ring

/-- (e) The centre is the half: 1 on the strip from 0 to 2, 4.5 on the closure 9. -/
theorem centre_is_half : (1 : ℝ) / 2 = 1 / 2 ∧ (9 / 2 : ℝ) / 9 = 1 / 2 ∧ ((0 : ℝ) + 2) / 2 = 1 := by
  norm_num

/-- (f) Their plug: a completed function, differentiable everywhere, with the mirror Λ(2 − s) = ε Λ(s)
    and ε² = 1. For an elliptic curve over ℚ this is a theorem of modularity (Wiles, Breuil–Conrad–
    Diamond–Taylor); it is not in Mathlib, and it is not filled here. -/
def TheirPlug (Λ : ℂ → ℂ) (ε : ℂ) : Prop :=
  Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = ε * Λ s) ∧ ε ^ 2 = 1

/-- Plugged in, the plug gives the paired zeros and, with ε = −1, the forced zero at the centre. -/
theorem plug_gives_pairs_and_centre (Λ : ℂ → ℂ) (ε : ℂ) (h : TheirPlug Λ ε) :
    (∀ s, Λ s = 0 ↔ Λ (mirror s) = 0) ∧ (ε = -1 → Λ 1 = 0) := by
  obtain ⟨-, hfe, hε2⟩ := h
  have hε : ε ≠ 0 := by rintro rfl; norm_num at hε2
  refine ⟨fun s => (zero_calls_its_mirror Λ ε hε hfe s).1, ?_⟩
  rintro rfl
  exact forced_centre_zero Λ (fun s => by rw [hfe s]; ring)

end Bastos.ARC.Birch1

#print axioms Bastos.ARC.Birch1.mirror_fixes_re_one
#print axioms Bastos.ARC.Birch1.zero_calls_its_mirror
#print axioms Bastos.ARC.Birch1.forced_centre_zero
#print axioms Bastos.ARC.Birch1.shift_by_half
#print axioms Bastos.ARC.Birch1.plug_gives_pairs_and_centre
```


## `birch/BirchStep3.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 3 · No factor vanishes at the centre: the zero is the sign

ARC corpus, Volume 5, chapter 13, [13.16] (Th): at the centre s = 1 of Birch and Swinnerton-Dyer,
no Euler factor vanishes. Like Riemann (Volume 5, chapter 4), the vanishing of L(E, 1) that the
conjecture ties to the rank cannot come from any factor of the product; it is a property of the
continuation.

For an elliptic curve E over ℚ and a prime p of good reduction, the curve has N_p = p + 1 − a_p
points over the field with p elements, and the local factor of L(E, s) is
(1 − a_p p^(−s) + p^(1 − 2s))^(−1). Hasse (1933): a_p² ≤ 4p.

(a) `euler_factor_at_centre`: at s = 1 the inner factor is 1 − a/p + 1/p = N/p, the count of the
    points read at its address: the factor of L(E, 1) at p is p / N_p.
(b) `hasse_gives_points`: under Hasse's bound, N_p = p + 1 − a_p > 0 for every p ≥ 2.
(c) `centre_factor_positive`: so every local factor at the centre is strictly positive.
(d) `every_finite_product_positive`: every finite Euler product at the centre is strictly
    positive. No finite part of their product can vanish at s = 1.
(e) `half_gap`: Hasse's bound gives absolute convergence only for Re s > 3/2; the centre lies one
    half below. The product does not reach the centre: their L(E, 1) is the continuation.
(f) `the_centre_zero_is_the_sign`: with their mirror Λ(2 − s) = −Λ(s) (root number −1), Λ(1) = 0,
    while every finite product of local factors at the centre is strictly positive. The zero at
    the centre is read from the sign of the mirror, not from any factor carried by the points.

As for Riemann (step 33, `the_continuation_is_the_gap`) and Yang-Mills (step 28): every local
factor at the centre is the count of the points at its address, and is never zero; the zero that
their statement counts at s = 1 belongs to the continuation (step 1, `TheirPlug`), not to the
product. The centre is the empty centre of the octagon (step 2).
-/

namespace Bastos.ARC.Birch3

/-- (a) At s = 1 the inner Euler factor is the point count over p. -/
theorem euler_factor_at_centre (p a : ℝ) (hp : p ≠ 0) :
    1 - a * p⁻¹ + p ^ ((1 : ℝ) - 2 * 1) = (p + 1 - a) / p := by
  have h : p ^ ((1 : ℝ) - 2 * 1) = p⁻¹ := by norm_num [Real.rpow_neg_one]
  rw [h]; field_simp; ring

/-- (b) Hasse's bound gives a positive point count. -/
theorem hasse_gives_points (p a : ℤ) (hp : 2 ≤ p) (hH : a ^ 2 ≤ 4 * p) : 0 < p + 1 - a := by
  by_contra h
  push_neg at h
  have ha : p + 1 ≤ a := by linarith
  have h0 : 0 ≤ p + 1 := by linarith
  have hsq : (p + 1) * (p + 1) ≤ a * a := mul_self_le_mul_self h0 ha
  nlinarith [sq_nonneg (p - 1)]

/-- (c) Every local factor at the centre, p / N_p, is strictly positive. -/
theorem centre_factor_positive (p a : ℤ) (hp : 2 ≤ p) (hH : a ^ 2 ≤ 4 * p) :
    0 < (p : ℝ) / ((p : ℝ) + 1 - a) := by
  have hN : (0 : ℝ) < (p : ℝ) + 1 - a := by exact_mod_cast hasse_gives_points p a hp hH
  have hp' : (0 : ℝ) < p := by exact_mod_cast (by linarith : (0 : ℤ) < p)
  exact div_pos hp' hN

/-- (d) Every finite Euler product at the centre is strictly positive. -/
theorem every_finite_product_positive (S : Finset ℤ) (a : ℤ → ℤ)
    (hS : ∀ p ∈ S, 2 ≤ p ∧ a p ^ 2 ≤ 4 * p) :
    0 < ∏ p ∈ S, (p : ℝ) / ((p : ℝ) + 1 - a p) :=
  Finset.prod_pos fun p hp => centre_factor_positive p (a p) (hS p hp).1 (hS p hp).2

/-- (e) Absolute convergence starts at 3/2; the centre is one half below. -/
theorem half_gap : (1 : ℝ) / 2 + 1 = 3 / 2 ∧ (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num

/-- (f) The zero at the centre is the sign of the mirror, while every finite product of local
    factors at the centre stays strictly positive. -/
theorem the_centre_zero_is_the_sign (Λ : ℂ → ℂ) (hfe : ∀ s, Λ (2 - s) = -Λ s) :
    Λ 1 = 0 ∧
      ∀ (S : Finset ℤ) (a : ℤ → ℤ), (∀ p ∈ S, 2 ≤ p ∧ a p ^ 2 ≤ 4 * p) →
        0 < ∏ p ∈ S, (p : ℝ) / ((p : ℝ) + 1 - a p) := by
  refine ⟨?_, fun S a hS => every_finite_product_positive S a hS⟩
  have h := hfe 1
  norm_num at h
  linear_combination h / 2

end Bastos.ARC.Birch3

#print axioms Bastos.ARC.Birch3.euler_factor_at_centre
#print axioms Bastos.ARC.Birch3.hasse_gives_points
#print axioms Bastos.ARC.Birch3.centre_factor_positive
#print axioms Bastos.ARC.Birch3.every_finite_product_positive
#print axioms Bastos.ARC.Birch3.half_gap
#print axioms Bastos.ARC.Birch3.the_centre_zero_is_the_sign
```


## `birch/BirchStep5.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 5 · The mirror is 9 − x, it erases half the coefficients,
# and reading modulo p confuses a closed point with a turning one

(a) `mirror_is_nine_minus`: scaled by 9/2, their mirror s ↦ 2 − s is the cadastre's x ↦ 9 − x;
    their centre s = 1 lands on 4.5, the empty centre; the four pairs 1-8, 2-7, 3-6, 4-5 are
    exchanged by it.
(b) `minus_erases_even`, `plus_erases_odd`: write Λ(1 + t) = Σ cₙ tⁿ at the centre. The mirror
    Λ(1 − t) = ε Λ(1 + t) reads coefficient by coefficient (−1)ⁿ cₙ = ε cₙ. With ε = −1 every
    even coefficient is erased; with ε = +1 every odd coefficient is erased. The mirror fixes the
    parity of the order at the centre, and erases one half of the coefficients, whatever the curve.
(c) `turning_point`, `closed_point`, `modulo_five_confuses`: on the curve y² = x³ − 36x of the first
    triangle 3-4-5, the point (−6, 0) closes (y = 0, order 2) and the point (294, 5040) turns
    (y ≠ 0, infinite order: the torsion of this curve is the three points with y = 0, F).
    Read modulo 5, both have the same address (4, 0). Each local factor of their L-function counts
    the points of the curve read modulo p: that reading confuses the closed point with the turning
    one, as their spectrum confuses the states in Yang-Mills (step 27, `infinite_fibre_wilson`).
-/

namespace Bastos.ARC.Birch5

/-- (a) Scaled by 9/2, their mirror is x ↦ 9 − x, and their centre is 4.5. -/
theorem mirror_is_nine_minus (s : ℝ) :
    (9 / 2) * (2 - s) = 9 - (9 / 2) * s ∧ (9 / 2 : ℝ) * 1 = 9 / 2 := by
  constructor <;> ring

/-- (a) The four pairs of the cadastre are exchanged by x ↦ 9 − x, around the empty centre. -/
theorem four_pairs : (9 - 1 = 8 ∧ 9 - 2 = 7 ∧ 9 - 3 = 6 ∧ 9 - 4 = 5) ∧ ¬ ∃ x : ℕ, x + x = 9 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨x, hx⟩; omega

/-- (b) With the sign −1, the mirror erases every even coefficient at the centre. -/
theorem minus_erases_even (c : ℕ → ℂ) (hc : ∀ n, (-1 : ℂ) ^ n * c n = -c n) (k : ℕ) :
    c (2 * k) = 0 := by
  have h := hc (2 * k)
  have e : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [e, one_mul] at h
  linear_combination h / 2

/-- (b) With the sign +1, the mirror erases every odd coefficient at the centre. -/
theorem plus_erases_odd (c : ℕ → ℂ) (hc : ∀ n, (-1 : ℂ) ^ n * c n = c n) (k : ℕ) :
    c (2 * k + 1) = 0 := by
  have h := hc (2 * k + 1)
  have e : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [e] at h
  linear_combination -h / 2

/-- (c) (294, 5040) is a point of y² = x³ − 36 x, with y ≠ 0: it turns. -/
theorem turning_point : (5040 : ℤ) ^ 2 = 294 ^ 3 - 36 * 294 ∧ (5040 : ℤ) ≠ 0 := by norm_num

/-- (c) (−6, 0) is a point of y² = x³ − 36 x, with y = 0: it closes. -/
theorem closed_point : (0 : ℤ) ^ 2 = (-6) ^ 3 - 36 * (-6) := by norm_num

/-- (c) Read modulo 5, the closed point and the turning point have the same address. -/
theorem modulo_five_confuses :
    ((294 : ZMod 5), (5040 : ZMod 5)) = ((-6 : ZMod 5), (0 : ZMod 5)) := by decide

end Bastos.ARC.Birch5

#print axioms Bastos.ARC.Birch5.mirror_is_nine_minus
#print axioms Bastos.ARC.Birch5.four_pairs
#print axioms Bastos.ARC.Birch5.minus_erases_even
#print axioms Bastos.ARC.Birch5.plus_erases_odd
#print axioms Bastos.ARC.Birch5.turning_point
#print axioms Bastos.ARC.Birch5.modulo_five_confuses
```


## `birch/BirchStep7.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 7 · The law of the circle, for a circle of n steps

The author (5 December 2026): « They are entangled. No inverse, no tension. » « It is the law of
the circle of 9: 8 7 6 5 4 3 2 1 and 1 2 3 4 5 6 7 8; 2 4 6 8 1 3 5 7 and 7 5 3 1 8 6 4 2. The 9
does not exist without its 4.5, its central axis, its empty centre. »

On the circle of 9 the line of 9 − m is the line of m read backwards (Riemann, step 8,
`inverted_tables`). Here the same law is written for a circle of n steps, in any group: a point P
whose turn closes after n steps, n • P = 0.

(a) `inverse_reads_backwards`: the k-th step of the inverse is the (n − k)-th step of the point:
    k • (−P) = (n − k) • P. The line of the inverse is the line of the point read backwards.
(b) `nine_is_the_first_case`: on the circle of 9, k × (9 − m) and (9 − k) × m are the same place.
(c) `odd_circle_centre_empty`: on a circle with an odd number of steps, no step is its own
    inverse, except the closure: the centre is empty, like 4.5.
(d) `even_circle_centre_occupied`: on a circle with an even number of steps, the half-turn is its
    own inverse: the centre is occupied, by a point that closes in two steps.
(e) `enters_as_a_block`: a reading that keeps the law of addition (a group homomorphism, such as
    the reading of a curve modulo p) sends the k-th step of the point to the k-th step of its
    image, and the inverse to the inverse. The point never enters a count alone.
(f) `turn_divides_the_count`: in a finite group, the length of the turn of a point divides the
    count of the group. This is the receipt of the modulo: n_p divides N_p.
(g) `closed_turn_divides`: if the turn closes after n steps, its length divides n.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Birch7

variable {A : Type*} [AddCommGroup A]

/-- The steps of the inverse are the inverses of the steps. -/
theorem step_of_inverse (P : A) (k : ℕ) : k • (-P) = -(k • P) := by
  induction k with
  | zero => simp
  | succ k ih => rw [add_nsmul, add_nsmul, one_nsmul, one_nsmul, ih, neg_add]

/-- (a) The line of the inverse is the line of the point read backwards. -/
theorem inverse_reads_backwards (P : A) (n k : ℕ) (hk : k ≤ n) (hn : n • P = 0) :
    k • (-P) = (n - k) • P := by
  have h : (n - k) • P + k • P = 0 := by
    rw [← add_nsmul, Nat.sub_add_cancel hk, hn]
  rw [step_of_inverse]
  exact (eq_neg_of_add_eq_zero_left h).symm

/-- (b) The circle of 9 is the first case: k × (9 − m) and (9 − k) × m are the same place. -/
theorem nine_is_the_first_case : ∀ k m : ZMod 9, k * (9 - m) = (9 - k) * m := by decide

/-- An even number of steps of a point that is its own inverse closes. -/
theorem even_steps_close (Q : A) (h2 : Q + Q = 0) (j : ℕ) : (2 * j) • Q = 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, add_nsmul, ih, two_nsmul, h2, add_zero]

/-- (c) On a circle with an odd number of steps, a step that is its own inverse is the closure:
    the centre is empty. -/
theorem odd_circle_centre_empty (Q : A) (j : ℕ) (h2 : Q + Q = 0) (hn : (2 * j + 1) • Q = 0) :
    Q = 0 := by
  rw [add_nsmul, even_steps_close Q h2 j, one_nsmul, zero_add] at hn
  exact hn

/-- (d) On a circle with an even number of steps, the half-turn is its own inverse:
    the centre is occupied. -/
theorem even_circle_centre_occupied (P : A) (m : ℕ) (hn : (2 * m) • P = 0) :
    m • P + m • P = 0 := by
  rw [← add_nsmul, ← two_mul]
  exact hn

/-- (e) A reading that keeps the law of addition takes the point with all its steps and its
    inverse: the point never enters a count alone. -/
theorem enters_as_a_block {B : Type*} [AddCommGroup B] (f : A →+ B) (P : A) (k : ℕ) :
    f (k • P) = k • f P ∧ f (-P) = -f P :=
  ⟨by simp, by simp⟩

/-- (f) The receipt of the modulo: in a finite count, the length of the turn divides the count. -/
theorem turn_divides_the_count (G : Type*) [AddGroup G] (x : G) :
    addOrderOf x ∣ Nat.card G :=
  addOrderOf_dvd_natCard x

/-- (g) If the turn closes after n steps, its length divides n. -/
theorem closed_turn_divides (P : A) (n : ℕ) (hn : n • P = 0) : addOrderOf P ∣ n :=
  addOrderOf_dvd_of_nsmul_eq_zero hn

end Bastos.ARC.Birch7

#print axioms Bastos.ARC.Birch7.step_of_inverse
#print axioms Bastos.ARC.Birch7.inverse_reads_backwards
#print axioms Bastos.ARC.Birch7.nine_is_the_first_case
#print axioms Bastos.ARC.Birch7.even_steps_close
#print axioms Bastos.ARC.Birch7.odd_circle_centre_empty
#print axioms Bastos.ARC.Birch7.even_circle_centre_occupied
#print axioms Bastos.ARC.Birch7.enters_as_a_block
#print axioms Bastos.ARC.Birch7.turn_divides_the_count
#print axioms Bastos.ARC.Birch7.closed_turn_divides
```


## `birch/BirchStep7Curve.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib
import BirchStep7

/-!
# Birch and Swinnerton-Dyer, step 7 (on the curve) · The law of the circle on their own object

The author (5 December 2026): « The curve does not stop at the crest nor at the false base. It goes
down below their 0, by its inverses; otherwise it could not stand. » « The empty centre decides
how far their compensation goes down. »

The statements of step 7 are read here on Mathlib's own Weierstrass curve and its group of points.

(a) `descent_by_inverses`: on a curve y² + y = x³ + …, the inverse of the height y is −1 − y.
(b) `centre_between_addresses`: no whole height is its own inverse under y ↦ −1 − y: the centre of
    every pair is −1/2, between two addresses, on none. It is the link mirror of Yang-Mills
    (steps 26 and 30).
(c) `inverse_reads_backwards_on_the_curve`: for a point of the curve whose turn closes after n
    steps, the k-th step of its inverse is its own (n − k)-th step.
(d) `turn_divides_the_count_on_the_curve`: the length of the turn of a point divides the count of
    the points of the curve. Over the field with p elements this is n_p ∣ N_p.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Birch7Curve

/-- (a) On a curve y² + y = x³ + …, the curve goes down by its inverses: y ↦ −1 − y. -/
theorem descent_by_inverses {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 1) (x y : R) : W.negY x y = -1 - y := by
  first
    | (rw [WeierstrassCurve.Affine.negY, h1, h3]; ring)
    | (simp only [WeierstrassCurve.Affine.negY, h1, h3]; ring)
    | (unfold WeierstrassCurve.Affine.negY; rw [h1, h3]; ring)

/-- (b) The centre of the descent is between two addresses: no whole height is its own inverse. -/
theorem centre_between_addresses (y : ℤ) : -1 - y ≠ y := by omega

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F}

/-- (c) On the curve: the line of the inverse is the line of the point read backwards. -/
theorem inverse_reads_backwards_on_the_curve (P : W.Point) (n k : ℕ) (hk : k ≤ n)
    (hn : n • P = 0) : k • (-P) = (n - k) • P :=
  Bastos.ARC.Birch7.inverse_reads_backwards P n k hk hn

/-- (d) On the curve: the length of the turn of a point divides the count of the points. -/
theorem turn_divides_the_count_on_the_curve (P : W.Point) :
    addOrderOf P ∣ Nat.card W.Point :=
  addOrderOf_dvd_natCard P

end Bastos.ARC.Birch7Curve

#print axioms Bastos.ARC.Birch7Curve.descent_by_inverses
#print axioms Bastos.ARC.Birch7Curve.centre_between_addresses
#print axioms Bastos.ARC.Birch7Curve.inverse_reads_backwards_on_the_curve
#print axioms Bastos.ARC.Birch7Curve.turn_divides_the_count_on_the_curve
```


## `birch/BirchStep9.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 9 · The rank belongs to the circle, not to the curve

The author (5 December 2026): « It is attached to a circle shifted by the modulo. Nothing
attaches to a curve: the curve is the defect. »

A point that turns is a circle that does not close. The modulo closes it. The rank is the
number of circles that do not close and do not depend on one another. No curve is needed to
say it: only the law of addition (step 7).

(a) `turns_iff_never_closes`: a point turns when no number of steps brings it back.
(b) `modulo_closes_the_circle`: read in a finite group by a reading that keeps the law of
    addition, the same point closes after a whole number of steps, and that number divides the
    count of the group (step 7, `turn_divides_the_count`).
(c) `inverse_turns_with_the_point`: a point and its inverse have the same turn. They are one
    circle read in two directions.
(d) `independent_circles_turn`: r points that do not depend on one another are r circles that
    do not close.
Nothing is assumed beyond what each statement says.

What is not here: the law « one per turn » of step 8 for the product of the counts.
-/

namespace Bastos.ARC.Birch9

variable {A : Type*} [AddCommGroup A]

/-- A point turns: its circle does not close. -/
def Turns (P : A) : Prop := addOrderOf P = 0

/-- (a) A point turns when no number of steps brings it back. -/
theorem turns_iff_never_closes (P : A) : Turns P ↔ ∀ n : ℕ, 0 < n → n • P ≠ 0 :=
  addOrderOf_eq_zero_iff'

/-- (b) The modulo closes the circle, and the closed turn divides the count. -/
theorem modulo_closes_the_circle {G : Type*} [AddCommGroup G] [Finite G] (f : A →+ G) (P : A) :
    0 < addOrderOf (f P) ∧ addOrderOf (f P) ∣ Nat.card G :=
  ⟨(isOfFinAddOrder_of_finite (f P)).addOrderOf_pos, addOrderOf_dvd_natCard (f P)⟩

/-- (c) A point and its inverse have the same turn. -/
theorem inverse_turns_with_the_point (P : A) : addOrderOf (-P) = addOrderOf P :=
  addOrderOf_neg P

/-- (d) Independent points are circles that do not close. -/
theorem independent_circles_turn {r : ℕ} (v : Fin r → A) (hv : LinearIndependent ℤ v)
    (i : Fin r) : Turns (v i) := by
  rw [turns_iff_never_closes]
  intro n hn h
  have h0 : Finsupp.linearCombination ℤ v (Finsupp.single i (n : ℤ)) = 0 := by
    rw [Finsupp.linearCombination_single, natCast_zsmul, h]
  have h1 : Finsupp.single i (n : ℤ) = 0 := linearIndependent_iff.mp hv _ h0
  have h2 : (n : ℤ) = 0 := Finsupp.single_eq_zero.mp h1
  omega

end Bastos.ARC.Birch9
```


## `birch/BirchStep10.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 10 · Aligned is not closed (dated correction, 5 December 2026)

Correction of step 7, `nine_is_the_first_case`, and of step 9, `modulo_closes_the_circle`.
Both were written by the scribe on the labels of the modulo, where the 9 is put to 0, and both
used the word « closes ». The author (5 December 2026): « The modulo does not close the circle.
It creates the shift of rank. » « We remove the 9. The centre is shifted. It is a scrambling. »

Here the same count is made on the numbers, the 9 kept as 9.

(a) `aligned_not_closed`: k × (9 − m) and (9 − k) × m differ by 9 × (k − m): same address,
    k − m turns apart.
(b) `equal_only_when_same`: as numbers they are equal only when k = m.
(c) `walk_never_returns`: a number moved by t turns of 9, t > 0, is never the number it left.
(d) `labels_forget_turns`: the modulo gives 1, 10 and 19 the same label; the numbers differ.
(e) `centre_empty_nine_kept`: with the 9 kept, the mirror x ↦ 9 − x has no fixed number: the
    centre is empty (4.5).
(f) `centre_occupied_under_modulo`: on the labels of the modulo, the mirror has exactly one
    fixed label, 0: the 9, put to 0, sits at the centre.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Birch10

/-- (a) Same address, k − m turns apart. -/
theorem aligned_not_closed (k m : ℤ) : k * (9 - m) - (9 - k) * m = 9 * (k - m) := by ring

/-- (b) As numbers, the two sides are equal only when k = m. -/
theorem equal_only_when_same (k m : ℤ) : k * (9 - m) = (9 - k) * m ↔ k = m := by
  constructor
  · intro h
    have h2 : 9 * (k - m) = 0 := by linear_combination h
    omega
  · intro h
    subst h
    ring

/-- (c) Turns never bring a number back to itself. -/
theorem walk_never_returns (n t : ℕ) (ht : 0 < t) : n + 9 * t ≠ n := by omega

/-- (d) The modulo gives 1, 10 and 19 the same label; the numbers differ. -/
theorem labels_forget_turns :
    ((10 : ZMod 9) = 1 ∧ (19 : ZMod 9) = 1) ∧ ((10 : ℕ) ≠ 1 ∧ (19 : ℕ) ≠ 1 ∧ (19 : ℕ) ≠ 10) :=
  ⟨⟨by decide, by decide⟩, by decide, by decide, by decide⟩

/-- (e) With the 9 kept, the mirror has no fixed number: the centre is empty. -/
theorem centre_empty_nine_kept (x : ℤ) : 9 - x ≠ x := by omega

/-- (f) Under the modulo, the mirror has exactly one fixed label: 0, the 9 put to 0. -/
theorem centre_occupied_under_modulo : ∀ x : ZMod 9, -x = x ↔ x = 0 := by decide

end Bastos.ARC.Birch10
```


## `birch/BirchStep11.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 11 · The count under the scrambling

The author (5 December 2026): « My arithmetic table, shifted by the non-closure. We remove the
9. The centre is shifted. It is a scrambling. » « The modulo does not close the circle. It
creates the shift of rank, and that shift is the curve. »

Step 10 says it for the table of 9. Here it is said for a point that turns (a circle that
never closes) read by any reading that keeps the law of addition and gives finitely many
labels, such as the reading of a curve modulo p. Write n for the number of steps after which
the label of the point comes back.

(a) `label_returns_point_does_not`: after n steps the label is back at the start; the point
    is not. Aligned, not closed.
(b) `same_label_turns_apart`: the steps k and k + n × t have the same label, and they are
    different points, for every t > 0. The reading forgets t, the turns.
(c) `labels_divide_the_count`: n divides the count of the labels (step 7).
(d) `inverse_same_alignment`: the inverse aligns after the same n steps.
Nothing is assumed beyond what each statement says.

What is not here: the law « one per turn » of step 8 for the product of the counts.
-/

namespace Bastos.ARC.Birch11

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G]

/-- (a) After n steps the label is back; the point is not. -/
theorem label_returns_point_does_not [Finite G] (f : A →+ G) (P : A) (hP : addOrderOf P = 0) :
    0 < addOrderOf (f P) ∧ f (addOrderOf (f P) • P) = 0 ∧ addOrderOf (f P) • P ≠ 0 := by
  have hpos : 0 < addOrderOf (f P) := (isOfFinAddOrder_of_finite (f P)).addOrderOf_pos
  refine ⟨hpos, ?_, ?_⟩
  · rw [map_nsmul]
    exact addOrderOf_nsmul_eq_zero (f P)
  · exact (addOrderOf_eq_zero_iff'.mp hP) _ hpos

/-- (b) Same label, t turns apart: the reading forgets the turns. -/
theorem same_label_turns_apart [Finite G] (f : A →+ G) (P : A) (hP : addOrderOf P = 0)
    (k t : ℕ) (ht : 0 < t) :
    f ((k + addOrderOf (f P) * t) • P) = f (k • P) ∧
      (k + addOrderOf (f P) * t) • P ≠ k • P := by
  have hpos : 0 < addOrderOf (f P) := (isOfFinAddOrder_of_finite (f P)).addOrderOf_pos
  constructor
  · have h0 : (addOrderOf (f P) * t) • f P = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_right _ _)
    rw [map_nsmul, map_nsmul, add_nsmul, h0, add_zero]
  · intro h
    rw [add_nsmul] at h
    have h1 : (addOrderOf (f P) * t) • P = 0 :=
      add_left_cancel (h.trans (add_zero _).symm)
    exact (addOrderOf_eq_zero_iff'.mp hP) _ (Nat.mul_pos hpos ht) h1

/-- (c) The number of steps of the alignment divides the count of the labels. -/
theorem labels_divide_the_count (f : A →+ G) (P : A) : addOrderOf (f P) ∣ Nat.card G :=
  addOrderOf_dvd_natCard (f P)

/-- (d) The inverse aligns after the same number of steps. -/
theorem inverse_same_alignment (f : A →+ G) (P : A) :
    addOrderOf (f (-P)) = addOrderOf (f P) := by
  rw [map_neg]
  exact addOrderOf_neg (f P)

end Bastos.ARC.Birch11
```


## `birch/BirchStep13.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 13 · The 1-9-1 is a spiral with a half opening

The author (5 December 2026): « The 1-9-1 is a spiral that keeps a half opening between the 9
and the 10. » « A spiral is a curve. »

Numbers are written n = 9 × turns + address, the address from 1 to 9, the 9 kept as 9
(`Base19`). No modulo is used in this file.

(a) `one_nine_one`: the address 9 of a turn, plus one, is the address 1 of the next turn:
    1, …, 9, then 1 again, one turn higher. This is the + 1: it does not add, it comes back.
(b) `never_the_one_below`: that 1 is never the 1 of the turn below. The spiral does not close.
(c) `same_proportion_every_turn`: from the address a of a turn to the address a of the next,
    there are always 9 steps. The same proportion at every turn.
(d) `half_opening`: between the 9 of a turn and the 1 of the next there is no number: the
    middle falls on a half. The opening is one half, at every turn.
(e) `half_of_the_closure`: the empty centre 4.5 is one half of 9, and the opening 9.5 is the
    empty centre one turn of 5 higher: 9.5 = 4.5 + 5.
(f) `code_163_on_the_spiral`: 163 is the address 1 after 18 turns, 18 = 9 + 9: the code 1-9-1
    (`Code163.two_turns`).
Nothing is assumed beyond what each statement says.

What is not here: the law « one per turn » of step 8 for the product of the counts of a curve.
-/

namespace Bastos.ARC.Birch13

/-- (a) 1-9-1: after the 9, the 1 of the next turn. -/
theorem one_nine_one (t : ℕ) : (9 * t + 9) + 1 = 9 * (t + 1) + 1 := by ring

/-- (b) The 1 of the next turn is never the 1 below. -/
theorem never_the_one_below (t : ℕ) : 9 * (t + 1) + 1 ≠ 9 * t + 1 := by omega

/-- (c) The same proportion at every turn: 9 steps from an address to itself one turn up. -/
theorem same_proportion_every_turn (t a : ℕ) : (9 * (t + 1) + a) - (9 * t + a) = 9 := by omega

/-- (d) The half opening: no number sits in the middle between the 9 and the next 1. -/
theorem half_opening (t n : ℤ) : 2 * n ≠ (9 * t + 9) + (9 * (t + 1) + 1) := by omega

/-- (e) The empty centre is one half of the closure; the opening is the centre, 5 higher. -/
theorem half_of_the_closure :
    ((9 : ℚ) / 2) / 9 = 1 / 2 ∧ ((9 : ℚ) + 10) / 2 = 9 / 2 + 5 := by
  constructor <;> norm_num

/-- (f) 163 on the spiral: address 1 after 18 turns, 18 = 9 + 9. -/
theorem code_163_on_the_spiral : (163 : ℕ) = 9 * 18 + 1 ∧ (18 : ℕ) = 9 + 9 := by decide

end Bastos.ARC.Birch13
```


## `birch/BirchStep17.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 17 · The symmetry is chiral: a pair, never one side

The author (5 December 2026): « The reason is chiral. » A curve and its mirror (its quadratic
twist) are a left-right pair. At a prime where the mirror flips the sign, the two counts are
N = p + 1 − a and N' = p + 1 + a, with a the écart. The symmetry is exact, but on the pair:
the two écarts are opposite, +a and −a, and the empty centre p + 1 sits between them, on neither.

This file writes that chiral structure, on the counts. It is pure arithmetic of the écart;
nothing here is assumed.

(a) `chiral_pair_sums_to_centre`: N + N' = 2 (p + 1). The pair sums to twice the empty centre.
(b) `ecarts_are_opposite`: the écart of one side is the opposite of the écart of the other.
    The symmetry is in the pair, antisymmetric in the écart: this is the chirality.
(c) `member_on_centre_iff`: a single side sits on the centre exactly when its écart is zero;
    otherwise it is off-centre, on one hand only.
(d) `one_side_does_not_give_the_pair`: from one count alone (one value of N) the écart a is not
    fixed — every a gives a valid N' on the other side. One hand does not carry the pair's law.

What is not here, and is cited, not proved:
- that the quadratic twist realizes a' = −a at the flip primes (classical; needs the twist and
  point counts, absent from Mathlib);
- that the rank of a single curve is fixed by no finite count of primes (the author's thesis:
  a global, retrospective invariant, read-only from the whole; Faltings 1983 for the infinite
  list). Neither is a theorem of this file.
-/

namespace Bastos.ARC.Birch17

/-- (a) The chiral pair sums to twice the empty centre. -/
theorem chiral_pair_sums_to_centre (p a : ℤ) : (p + 1 - a) + (p + 1 + a) = 2 * (p + 1) := by ring

/-- (b) The two écarts are opposite: chirality. -/
theorem ecarts_are_opposite (p a : ℤ) :
    ((p + 1 - a) - (p + 1)) = -(((p + 1 + a) - (p + 1))) := by ring

/-- (c) A single side sits on the centre exactly when its écart is zero. -/
theorem member_on_centre_iff (p a : ℤ) : p + 1 - a = p + 1 ↔ a = 0 := by
  constructor <;> intro h <;> omega

/-- (d) One count does not fix the écart: the other side is free. -/
theorem one_side_does_not_give_the_pair (p N : ℤ) :
    ∀ a : ℤ, ∃ N' : ℤ, N = p + 1 - a → N' = p + 1 + a := fun a => ⟨p + 1 + a, fun _ => rfl⟩

end Bastos.ARC.Birch17

#print axioms Bastos.ARC.Birch17.chiral_pair_sums_to_centre
#print axioms Bastos.ARC.Birch17.ecarts_are_opposite
#print axioms Bastos.ARC.Birch17.member_on_centre_iff
#print axioms Bastos.ARC.Birch17.one_side_does_not_give_the_pair
```


## `birch/BirchStep18.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-!
# Birch and Swinnerton-Dyer, step 18 · On the counts, one side gives the other
# (dated correction of step 17 (d), 6 December 2026)

Step 17 (d), `one_side_does_not_give_the_pair`, was written by the scribe with a statement that
holds for every number N and therefore says nothing; and the sentence placed on it, « from one
count alone the écart is not fixed », is contradicted by step 17 (a) itself. Step 17 is kept in
the repository as it was (nothing is erased); this step states what the counts do say.

A curve and its mirror, at a prime p where the mirror flips the sign: N = p + 1 − a and
N' = p + 1 + a. The empty count is p + 1.

(a) `one_side_gives_the_other`: N' = 2 (p + 1) − N. On the counts the pair is one single datum.
(b) `ecart_fixed_by_one_side`: one count N, with p, fixes the écart a.
(c) `centre_on_neither_side`: when the écart is not zero, neither side sits on the centre p + 1.
(d) `sides_equal_iff`: the two sides are the same number only when the écart is zero.
(e) `mirror_has_no_fixed_side`: the mirror N ↦ 2 (p + 1) − N fixes only the centre p + 1 itself.

What is not here, and is cited, not proved: that the *rank* of a curve and the rank of its mirror
are independent (the author's chirality lives there, not on the counts).
This file imports nothing. Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Birch18

/-- (a) On the counts, one side gives the other. -/
theorem one_side_gives_the_other (p a N N' : Int) (h : N = p + 1 - a) (h' : N' = p + 1 + a) :
    N' = 2 * (p + 1) - N := by omega

/-- (b) One count, with p, fixes the écart. -/
theorem ecart_fixed_by_one_side (p N a a' : Int) (h : N = p + 1 - a) (h' : N = p + 1 - a') :
    a = a' := by omega

/-- (c) When the écart is not zero, neither side sits on the centre. -/
theorem centre_on_neither_side (p a : Int) (ha : a ≠ 0) :
    p + 1 - a ≠ p + 1 ∧ p + 1 + a ≠ p + 1 := by
  constructor <;> omega

/-- (d) The two sides are the same number only when the écart is zero. -/
theorem sides_equal_iff (p a : Int) : p + 1 - a = p + 1 + a ↔ a = 0 := by
  constructor <;> intro h <;> omega

/-- (e) The mirror of the counts fixes only the centre. -/
theorem mirror_has_no_fixed_side (p N : Int) : 2 * (p + 1) - N = N ↔ N = p + 1 := by
  constructor <;> intro h <;> omega

end Bastos.ARC.Birch18

#print axioms Bastos.ARC.Birch18.one_side_gives_the_other
#print axioms Bastos.ARC.Birch18.ecart_fixed_by_one_side
#print axioms Bastos.ARC.Birch18.centre_on_neither_side
#print axioms Bastos.ARC.Birch18.sides_equal_iff
#print axioms Bastos.ARC.Birch18.mirror_has_no_fixed_side
```


## `birch/BirchStep19.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).

Birch and Swinnerton-Dyer, step 19: the assembly. The curve is the gap.

The author (6 December 2026): « The elliptic curve is the gap of Yang-Mills, in Birch. »
The same form as Yang-Mills (step 28, `le_gap_n_a_jamais_existe`) and Riemann (step 33): every
field is a theorem already proved at its own step, without `sorry` and without any added axiom.

The name of the assembly is the author's thesis. What Lean certifies is each field, one by one,
and nothing more: no field states that the rank equals an order of vanishing, and no field
states the contrary. The fields are in three groups.

What exists, the closure kept: the two coordinates of a number, the empty centre, the spiral
that does not close, the count of the points that is never zero, the point that enters with its
inverse, and the rank as a number of circles that do not close.

The gestures of the reading: the closure moved out of the address and written 0, the centre
occupied, the label that comes back when the point does not, the closed point and the turning
point given one address, the zero put at the centre by the sign alone.

The pair: on the counts the two sides sum to twice the empty centre and one side gives the
other; in the writing y² + y of the curve, the mirror of the heights has no fixed address.

Dated correction, 6 December 2026 (after an outside reading). The field `on_their_own_curve` was
stated for any field F; over a field without end Lean gives the count 0, and everything divides
0: the statement said nothing there. It now asks for a finite count, and says that the count is
not 0. Two fields are added so that the curve of step 5 is in the assembly with its two points:
`closing_point_on_the_curve` and `turning_point_on_the_curve`; and two for steps 20 and 21.
-/
import Mathlib
import Adresse
import LeurModulo
import BirchStep1
import BirchStep3
import BirchStep5
import BirchStep7
import BirchStep7Curve
import BirchStep9
import BirchStep10
import BirchStep11
import BirchStep13
import BirchStep17
import BirchStep18
import BirchStep20
import BirchStep21

namespace Bastos.ARC.Birch19

open Bastos.ARC

/-- The curve is the gap: what exists, what the reading does, and the pair, field by field. -/
structure TheCurveIsTheGap : Prop where
  /-- Adresse: every number is 9 × turns + address, the address from 1 to 9, never 0. -/
  two_coordinates : ∀ n : ℕ, 0 < n →
    n = 9 * Adresse.tours n + Adresse.addr n ∧ 1 ≤ Adresse.addr n ∧ Adresse.addr n ≤ 9
  /-- Step 10: with the 9 kept, the mirror x ↦ 9 − x has no fixed number: the centre is empty. -/
  centre_empty : ∀ x : ℤ, 9 - x ≠ x
  /-- Step 13: the 1 of the next turn is never the 1 below: the spiral does not close. -/
  spiral_does_not_close : ∀ t : ℕ, 9 * (t + 1) + 1 ≠ 9 * t + 1
  /-- Step 3: under Hasse's bound, the count of the points is never zero. -/
  count_never_zero : ∀ p a : ℤ, 2 ≤ p → a ^ 2 ≤ 4 * p → 0 < p + 1 - a
  /-- Step 3: every finite product of the factors at the centre is strictly positive. -/
  no_finite_product_vanishes : ∀ (S : Finset ℤ) (a : ℤ → ℤ),
    (∀ p ∈ S, 2 ≤ p ∧ a p ^ 2 ≤ 4 * p) → 0 < ∏ p ∈ S, (p : ℝ) / ((p : ℝ) + 1 - a p)
  /-- Step 7: the line of the inverse is the line of the point read backwards. -/
  point_with_its_inverse : ∀ (A : Type) [AddCommGroup A] (P : A) (n k : ℕ),
    k ≤ n → n • P = 0 → k • (-P) = (n - k) • P
  /-- Step 7, on Mathlib's own Weierstrass curve, when the count is finite (as over the field
      with p elements): the count is not 0, and the turn of a point divides it. -/
  on_their_own_curve : ∀ (F : Type) [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F)
    [Finite W.Point] (P : W.Point), 0 < Nat.card W.Point ∧ addOrderOf P ∣ Nat.card W.Point
  /-- Step 9: independent points are circles that do not close. -/
  rank_is_open_circles : ∀ (A : Type) [AddCommGroup A] (r : ℕ) (v : Fin r → A),
    LinearIndependent ℤ v → ∀ i : Fin r, Birch9.Turns (v i)
  /-- LeurModulo: at the closure, their reading writes 0 and counts one turn more. -/
  closure_moved : ∀ b n : ℕ, 0 < b → 0 < n → Adresse.address b n = b →
    n % b = 0 ∧ n / b = Adresse.turns b n + 1
  /-- Step 10: on their labels the mirror has exactly one fixed label, 0: the centre is occupied. -/
  centre_occupied : ∀ x : ZMod 9, -x = x ↔ x = 0
  /-- Step 10: same address, k − m turns apart: aligned is not closed. -/
  aligned_not_closed : ∀ k m : ℤ, k * (9 - m) - (9 - k) * m = 9 * (k - m)
  /-- Step 11: after n steps the label is back; the point is not. -/
  label_returns_point_does_not : ∀ (A G : Type) [AddCommGroup A] [AddCommGroup G] [Finite G]
    (f : A →+ G) (P : A), addOrderOf P = 0 →
    0 < addOrderOf (f P) ∧ f (addOrderOf (f P) • P) = 0 ∧ addOrderOf (f P) • P ≠ 0
  /-- Step 11: same label, t turns apart: the reading forgets the turns. -/
  reading_forgets_the_turns : ∀ (A G : Type) [AddCommGroup A] [AddCommGroup G] [Finite G]
    (f : A →+ G) (P : A), addOrderOf P = 0 → ∀ k t : ℕ, 0 < t →
    f ((k + addOrderOf (f P) * t) • P) = f (k • P) ∧ (k + addOrderOf (f P) * t) • P ≠ k • P
  /-- Step 5: read at 5, the closed point and the turning point have the same address. -/
  closed_and_turning_confused :
    ((294 : ZMod 5), (5040 : ZMod 5)) = ((-6 : ZMod 5), (0 : ZMod 5))
  /-- Step 5: (−6, 0) is a point of y² = x³ − 36x; its height is 0: it closes in two steps. -/
  closing_point_on_the_curve : (0 : ℤ) ^ 2 = (-6) ^ 3 - 36 * (-6)
  /-- Step 5: (294, 5040) is a point of the same curve, and it has a height. -/
  turning_point_on_the_curve : (5040 : ℤ) ^ 2 = 294 ^ 3 - 36 * 294 ∧ (5040 : ℤ) ≠ 0
  /-- Step 20: two steps from (294, 5040) reach a point of abscissa (1201/140)², on the curve. -/
  two_steps_on_the_curve : 1726556399 ^ 2 + 36 * 1201 ^ 2 * 140 ^ 4 = (1201 ^ 2) ^ 3
  /-- Step 21: the square of the height 5040 is larger than 4 × 36³ (criterion of Lutz and
      Nagell, cited): the point turns. -/
  height_criterion : 0 < 4 * 36 ^ 3 ∧ 4 * 36 ^ 3 < 5040 ^ 2
  /-- Step 1: with the sign −1, the centre is a zero by the sign alone. -/
  zero_by_the_sign : ∀ Λ : ℂ → ℂ, (∀ s, Λ (2 - s) = -Λ s) → Λ 1 = 0
  /-- Step 1: with the sign +1, nothing is forced at the centre. -/
  plus_forces_nothing : ∃ Λ : ℂ → ℂ, (∀ s, Λ (2 - s) = Λ s) ∧ Λ 1 ≠ 0
  /-- Step 5: scaled by 9/2, their mirror is x ↦ 9 − x and their centre is 4.5. -/
  their_mirror_is_nine_minus : ∀ s : ℝ,
    (9 / 2) * (2 - s) = 9 - (9 / 2) * s ∧ (9 / 2 : ℝ) * 1 = 9 / 2
  /-- Step 17: the pair of counts sums to twice the empty centre. -/
  pair_sums_to_centre : ∀ p a : ℤ, (p + 1 - a) + (p + 1 + a) = 2 * (p + 1)
  /-- Step 18: on the counts, one side gives the other. -/
  one_side_gives_the_other : ∀ p a N N' : ℤ, N = p + 1 - a → N' = p + 1 + a →
    N' = 2 * (p + 1) - N
  /-- Step 7, on the curve, in the writing y² + y = x³ + …: the mirror of the heights,
      y ↦ −1 − y, has no fixed address. The same formula as the link mirror of Yang-Mills
      (steps 26 and 30). In the writing y² = x³ + …, the mirror is y ↦ −y and fixes the height 0. -/
  link_mirror_no_fixed_address : ∀ y : ℤ, -1 - y ≠ y

/-- The assembly: every field is a theorem already proved. -/
theorem the_curve_is_the_gap : TheCurveIsTheGap where
  two_coordinates := Adresse.nine
  centre_empty := Birch10.centre_empty_nine_kept
  spiral_does_not_close := Birch13.never_the_one_below
  count_never_zero := Birch3.hasse_gives_points
  no_finite_product_vanishes := Birch3.every_finite_product_positive
  point_with_its_inverse := by
    intro A _ P n k hk hn
    exact Birch7.inverse_reads_backwards P n k hk hn
  on_their_own_curve := by
    intro F _ _ W _ P
    haveI : Nonempty W.Point := ⟨0⟩
    exact ⟨Nat.card_pos, Birch7Curve.turn_divides_the_count_on_the_curve P⟩
  rank_is_open_circles := by
    intro A _ r v hv i
    exact Birch9.independent_circles_turn v hv i
  closure_moved := LeurModulo.the_closure_is_moved
  centre_occupied := Birch10.centre_occupied_under_modulo
  aligned_not_closed := Birch10.aligned_not_closed
  label_returns_point_does_not := by
    intro A G _ _ _ f P hP
    exact Birch11.label_returns_point_does_not f P hP
  reading_forgets_the_turns := by
    intro A G _ _ _ f P hP k t ht
    exact Birch11.same_label_turns_apart f P hP k t ht
  closed_and_turning_confused := Birch5.modulo_five_confuses
  closing_point_on_the_curve := Birch5.closed_point
  turning_point_on_the_curve := Birch5.turning_point
  two_steps_on_the_curve := Birch20.double_is_on_the_curve
  height_criterion := Birch21.criterion_of_the_height
  zero_by_the_sign := Birch1.forced_centre_zero
  plus_forces_nothing := Birch1.no_forced_zero_plus
  their_mirror_is_nine_minus := Birch5.mirror_is_nine_minus
  pair_sums_to_centre := Birch17.chiral_pair_sums_to_centre
  one_side_gives_the_other := Birch18.one_side_gives_the_other
  link_mirror_no_fixed_address := Birch7Curve.centre_between_addresses

alias la_courbe_est_le_gap := the_curve_is_the_gap

end Bastos.ARC.Birch19

#print axioms Bastos.ARC.Birch19.the_curve_is_the_gap
```


## `birch/BirchStep20.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Adresse

/-!
# Birch and Swinnerton-Dyer, step 20 · Two steps on the curve of the triangle 3-4-5

Step 11 gives the mechanism: after n steps the label is back, the point is not. Here it is seen
on one number, coordinates in hand, on the curve y² = x³ − 36x of step 5.

The point P = (294, 5040) turns. Read at 5 it receives the label of the point that closes in two
steps (step 5). Take those two steps on the curve itself, over the rationals. The tangent at P
has slope 3601/140, and the double of P is the point

    2P = ( 1201² / 140² , 1726556399 / 140³ ).

Everything is written with whole numbers, the denominators cleared, and without the modulo.

(a) `tangent`: the slope at P is 3601/140.
(b) `abscissa_of_the_double`: the abscissa of 2P is (1201/140)².
(c) `height_of_the_double`: the height of 2P is 1726556399/140³.
(d) `double_is_on_the_curve`: 2P is a point of y² = x³ − 36x.
(e) `five_measures_the_denominator`: 5 measures 140 (its address on the circle of 5 is the
    closure, 5) and does not measure 1201 (its address is 1). Read at 5, the point 2P has no
    finite label: it is sent to the point that closes the curve.
(f) `the_point_is_still_there`: 2P is not that closing point: its denominator 140 is a number,
    and its abscissa is not the abscissa of P.
Nothing is assumed beyond what each statement says. The group law of the curve (that this point
is P + P) is the classical tangent construction, cited, not rebuilt here.
-/

namespace Bastos.ARC.Birch20

open Bastos.ARC.Adresse

/-- (a) The slope of the tangent at P = (294, 5040): 3601/140. -/
theorem tangent : 3601 * (2 * 5040) = 140 * (3 * 294 ^ 2 - 36) := by decide

/-- (b) The abscissa of 2P: slope² − 2 × 294 = (1201/140)². -/
theorem abscissa_of_the_double : 1201 ^ 2 + 2 * 294 * 140 ^ 2 = 3601 ^ 2 := by decide

/-- (c) The height of 2P: slope × (294 − abscissa) − 5040 = 1726556399/140³. -/
theorem height_of_the_double :
    1726556399 + 5040 * 140 ^ 3 + 3601 * 1201 ^ 2 = 3601 * 294 * 140 ^ 2 := by decide

/-- (d) 2P is on the curve y² = x³ − 36x (denominators cleared by 140⁶). -/
theorem double_is_on_the_curve :
    1726556399 ^ 2 + 36 * 1201 ^ 2 * 140 ^ 4 = (1201 ^ 2) ^ 3 := by decide

/-- (e) 5 measures the denominator and not the numerator. -/
theorem five_measures_the_denominator : address 5 140 = 5 ∧ address 5 1201 = 1 :=
  ⟨address_of 5 27 5 (by omega), address_of 5 240 1 (by omega)⟩

/-- (f) The point is still there: a true denominator, and an abscissa that is not that of P. -/
theorem the_point_is_still_there : 0 < 140 ∧ 1201 ^ 2 ≠ 294 * 140 ^ 2 := by decide

end Bastos.ARC.Birch20

#print axioms Bastos.ARC.Birch20.tangent
#print axioms Bastos.ARC.Birch20.abscissa_of_the_double
#print axioms Bastos.ARC.Birch20.height_of_the_double
#print axioms Bastos.ARC.Birch20.double_is_on_the_curve
#print axioms Bastos.ARC.Birch20.five_measures_the_denominator
#print axioms Bastos.ARC.Birch20.the_point_is_still_there
```


## `birch/BirchStep21.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Adresse

/-!
# Birch and Swinnerton-Dyer, step 21 · Where the turning point comes from, and where it is confused

On the curve y² = x³ − 36x of the triangle 3-4-5 (steps 5 and 20). The triangle itself is the
point G = (12, 36). The point P = (294, 5040) of step 5 is twice G, plus the closing point (6, 0).
Everything is written with whole numbers, the denominators cleared, and without the modulo.

(a) `triangle_on_the_curve`: G = (12, 36) is a point of the curve.
(b) `double_of_the_triangle`: the tangent at G has slope 11/2, and 2G = (25/4, 35/8 below the
    axis); 2G is on the curve.
(c) `not_a_whole_point`: 4 does not measure 25: the abscissa of 2G is not a whole number.
    By the theorem of Lutz and Nagell (1935, 1937; cited, not proved here) a point that closes
    has whole coordinates, and so has each of its multiples: G turns.
(d) `the_turning_point_is_two_triangles_and_a_closing_point`: the chord from 2G to (6, 0) has
    slope 35/2 downwards and meets the curve again at the mirror of (294, 5040):
    P = 2G + (6, 0).
(e) `criterion_of_the_height`: the square of the height 5040 is larger than 4 × 36³, so it does
    not measure it. By the same theorem, a point that closes and has a height has the square of
    its height measuring 4 × 36³: P turns.
(f) `confused_at_five_and_at_seven`: read at 5, the height of P has the address of the closure
    (5 measures 5040): P receives the label of a point with no height, a closing point. Read at
    7, the same: 7 measures 294 and 5040, and P receives the label of the closing point (0, 0).
(g) `distinguished_at_eleven`: read at 11, the height of P has the address 2: its label is not
    the label of a closing point.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Birch21

open Bastos.ARC.Adresse

/-- (a) The triangle 3-4-5 is the point G = (12, 36) of y² = x³ − 36x. -/
theorem triangle_on_the_curve : 36 ^ 2 + 36 * 12 = 12 ^ 3 := by decide

/-- (b) The tangent at G has slope 11/2; 2G = (25/4, −35/8); and 2G is on the curve
    (denominators cleared by 2, by 4 and by 64). -/
theorem double_of_the_triangle :
    11 * (2 * 36) = 2 * (3 * 12 ^ 2 - 36) ∧ 25 + 2 * 12 * 2 ^ 2 = 11 ^ 2 ∧
    11 * (12 * 4 - 25) + 35 = 36 * 8 ∧ 35 ^ 2 + 36 * 25 * 16 = 25 ^ 3 := by decide

/-- (c) The abscissa 25/4 of 2G is not a whole number: 25 is six turns of 4 and the address 1. -/
theorem not_a_whole_point : address 4 25 = 1 ∧ turns 4 25 = 6 :=
  ⟨address_of 4 6 1 (by omega), turns_of 4 6 1 (by omega)⟩

/-- (d) P = 2G + (6, 0): the two abscissas are 1/4 apart, so the chord has slope 35/2
    (downwards); its square gives the abscissa 294, and the height is 5040. -/
theorem the_turning_point_is_two_triangles_and_a_closing_point :
    25 = 6 * 4 + 1 ∧ 35 ^ 2 = 25 + 6 * 4 + 294 * 4 ∧
    35 * (294 * 4 - 25) + 35 = 5040 * 8 := by decide

/-- (e) The square of the height of P is larger than 4 × 36³: it does not measure it. -/
theorem criterion_of_the_height : 0 < 4 * 36 ^ 3 ∧ 4 * 36 ^ 3 < 5040 ^ 2 := by decide

/-- (f) Read at 5 and at 7, P receives the label of a closing point. -/
theorem confused_at_five_and_at_seven :
    address 5 5040 = 5 ∧ address 7 294 = 7 ∧ address 7 5040 = 7 :=
  ⟨address_of 5 1007 5 (by omega), address_of 7 41 7 (by omega), address_of 7 719 7 (by omega)⟩

/-- (g) Read at 11, the height of P has the address 2: not the label of a closing point. -/
theorem distinguished_at_eleven : address 11 294 = 8 ∧ address 11 5040 = 2 :=
  ⟨address_of 11 26 8 (by omega), address_of 11 458 2 (by omega)⟩

end Bastos.ARC.Birch21

#print axioms Bastos.ARC.Birch21.triangle_on_the_curve
#print axioms Bastos.ARC.Birch21.double_of_the_triangle
#print axioms Bastos.ARC.Birch21.not_a_whole_point
#print axioms Bastos.ARC.Birch21.the_turning_point_is_two_triangles_and_a_closing_point
#print axioms Bastos.ARC.Birch21.criterion_of_the_height
#print axioms Bastos.ARC.Birch21.confused_at_five_and_at_seven
#print axioms Bastos.ARC.Birch21.distinguished_at_eleven
```

# Annexe B. Fichiers conservés hors de la chaîne

Ces fichiers compilent et restent au dépôt. Ils ne font pas partie de la démonstration : l'annexe C dit pourquoi pour chacun. Les cinq derniers sont les fichiers du dossier `figure/` (la base 1-9, la numération sans zéro pour toute base, le 163 et le 189, l'octet, les mesures de la figure).


## `birch/BirchStep2.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib
import Adresse

/-!
# Birch and Swinnerton-Dyer, step 2 · The spiral of the octagon and its single centre

The author (4 December 2026): « It is the eight faces of the octagon, the eight 45 degrees; there
is no other centre that can produce them, logic by the inverse. » And: « the form is also a
spiral that winds. » The octagon does not close the count at 8: at every turn its eight faces
come back, one every 45°, one level higher.

Read under the axioms of the corpus: stripped of the tool (the modulo), Birch keeps only the octagon
at its centre, and the centre is the octet (Volume 2, chapter 10, octet theorem, `Octet.lean`;
chemistry: Abegg 1904, Lewis 1916). Read under the axioms of Lean: the statements below.

(a) `octagon_helix`: every positive integer r is written uniquely r = 8 × turns + face, with the
    face from 1 to 8 (the 8 kept as 8, never 0).
(b) `face_angle`: the face f sits at 45 × f degrees; eight faces close the turn, 8 × 45 = 360.
(c) `records_on_the_bottleneck`: 28 = 3 × 8 + 4 and 29 = 3 × 8 + 5: three turns, faces 4 and 5,
    the pair of the bottleneck (arithmetic only).
(d) `rotation_single_centre`: a rotation by 45° about a point c fixes c and nothing else: no other
    centre produces the eight faces.
(e) `only_octagon_at_45`: only the octagon has its central angle at 45°.
(f) `sixteen_three_ways`, `two_times_eight_card`: eight faces and eight angles make 16
    = 2 × 8 = 8 × 8 / 4 = 4²; the group ℤ/2 × ℤ/8 has 16 elements (Mazur 1977: the largest
    torsion over ℚ, cited, not proved here). Read under the axioms of the corpus: Birch is the octagon.
(g) `first_triangle`, `first_triangle_measures`: in 1 to 9, 3-4-5 is the only trio of neighbours
    that closes a right angle; its perimeter 12 has root 3 (the author: « 3 is the root, the code;
    12 is the first triangle »), its area is 6.
(h) `six_on_its_curve`: the triangle 3-4-5, of area 6 (the first with consecutive integer sides; 5 is already congruent), is the point (12, 36) of y² = x³ − 36x.
-/

namespace Bastos.ARC.Birch2

/-- The face on the octagon, with 8 kept as 8: the address on the circle of 8, found by
    subtraction alone (`Adresse.lean`; no modulo since 6 December 2026). -/
def face (r : ℕ) : ℕ := Bastos.ARC.Adresse.address 8 r

/-- The number of completed turns before the face. -/
def turns (r : ℕ) : ℕ := Bastos.ARC.Adresse.turns 8 r

/-- (a) Existence: every positive r is 8 × turns + face, face from 1 to 8. -/
theorem octagon_helix (r : ℕ) (hr : 0 < r) :
    r = 8 * turns r + face r ∧ 1 ≤ face r ∧ face r ≤ 8 :=
  ⟨Bastos.ARC.Adresse.helix 8 r, Bastos.ARC.Adresse.address_bounds 8 r (by omega) hr⟩

/-- (a) Uniqueness: two writings with faces from 1 to 8 are the same writing. -/
theorem octagon_helix_unique (k f k' f' : ℕ) (hf : 1 ≤ f ∧ f ≤ 8) (hf' : 1 ≤ f' ∧ f' ≤ 8)
    (h : 8 * k + f = 8 * k' + f') : k = k' ∧ f = f' := by
  omega

/-- (b) The face f sits at 45 × f degrees; eight faces close the turn. -/
theorem face_angle : (∀ f, 1 ≤ f → f ≤ 8 → 45 * f ≤ 360) ∧ 8 * 45 = 360 ∧ 360 / 8 = 45 := by
  refine ⟨fun f _ h => by omega, by norm_num, by norm_num⟩

/-- (c) The two known records land on faces 4 and 5 after three turns. -/
theorem records_on_the_bottleneck :
    face 28 = 4 ∧ turns 28 = 3 ∧ face 29 = 5 ∧ turns 29 = 3 := by decide

open Complex in
/-- The rotation by 45° (π/4) is not the identity. -/
theorem eighth_turn_ne_one : exp (((Real.pi / 4 : ℝ) : ℂ) * I) ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [exp_ofReal_mul_I_re, one_re, Real.cos_pi_div_four] at hre
  have h2 : Real.sqrt 2 = 2 := by linarith
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [h2] at this; norm_num at this

open Complex in
/-- (d) A rotation by 45° about c fixes c and nothing else. -/
theorem rotation_single_centre (c z : ℂ) :
    c + exp (((Real.pi / 4 : ℝ) : ℂ) * I) * (z - c) = z ↔ z = c := by
  set ω := exp (((Real.pi / 4 : ℝ) : ℂ) * I)
  have hω : ω - 1 ≠ 0 := sub_ne_zero.mpr eighth_turn_ne_one
  constructor
  · intro h
    have : (ω - 1) * (z - c) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hω
    · exact sub_eq_zero.mp h1
  · rintro rfl; simp

/-! ## The octagon alone, its sixteen, and the first triangle -/

/-- (e) Only the octagon has its central angle at 45°: 360 = 45 × n exactly when n = 8. -/
theorem only_octagon_at_45 (n : ℕ) : 360 = 45 * n ↔ n = 8 := by omega

/-- (f) Eight faces and eight angles: 8 + 8 = 16, written three ways: 2 × 8, 8 × 8 / 4, 4². -/
theorem sixteen_three_ways : 8 + 8 = 16 ∧ 2 * 8 = 16 ∧ 8 * 8 / 4 = 16 ∧ 4 ^ 2 = 16 := by norm_num

/-- (f) The group ℤ/2 × ℤ/8 has exactly 16 elements. By Mazur's theorem (1977, cited as a fact,
    not proved here), it is the largest torsion of an elliptic curve over ℚ. -/
theorem two_times_eight_card : Fintype.card (ZMod 2 × ZMod 8) = 16 := by
  simp [Fintype.card_prod, ZMod.card]

/-- (g) In 1 2 3 4 5 6 7 8 9, among the seven trios of neighbours, only 3-4-5 closes a right angle. -/
theorem first_triangle (a : ℕ) (h1 : 1 ≤ a) (h7 : a ≤ 7) :
    a ^ 2 + (a + 1) ^ 2 = (a + 2) ^ 2 ↔ a = 3 := by
  interval_cases a <;> decide

/-- The digital root, with 9 kept as 9: the address on the circle of 9 (`Adresse.lean`). -/
def droot (n : ℕ) : ℕ := Bastos.ARC.Adresse.address 9 n

/-- (g) The first triangle: its perimeter is 12, of root 3; its area is 6; the perimeter is
    twice the area. -/
theorem first_triangle_measures :
    3 + 4 + 5 = 12 ∧ droot 12 = 3 ∧ 3 * 4 / 2 = 6 ∧ 12 = 2 * 6 := by decide

/-- (h) The first triangle with consecutive integer sides, 3-4-5, of area 6, is the point (12, 36) of the curve
    y² = x³ − 36 x (the curve of n = 6). -/
theorem six_on_its_curve : (36 : ℤ) ^ 2 = 12 ^ 3 - 36 * 12 := by norm_num

end Bastos.ARC.Birch2

#print axioms Bastos.ARC.Birch2.octagon_helix
#print axioms Bastos.ARC.Birch2.octagon_helix_unique
#print axioms Bastos.ARC.Birch2.records_on_the_bottleneck
#print axioms Bastos.ARC.Birch2.rotation_single_centre
#print axioms Bastos.ARC.Birch2.only_octagon_at_45
#print axioms Bastos.ARC.Birch2.two_times_eight_card
#print axioms Bastos.ARC.Birch2.first_triangle
#print axioms Bastos.ARC.Birch2.first_triangle_measures
#print axioms Bastos.ARC.Birch2.six_on_its_curve
```


## `birch/BirchStep4.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).

Birch and Swinnerton-Dyer, step 4: the assembly. The zero at the centre is the continuation.
As for Riemann (step 33) and Yang-Mills (step 28): every field is a theorem already proved at its
own step, without `sorry` and without any added axiom.

The author (4 December 2026): « Hodge and Birch are an inverted Riemann. »
« The octet is not a reading, it is a theorem. »
-/
import Mathlib
import BirchStep1
import BirchStep2
import BirchStep3

namespace Bastos.ARC.Birch4

open Bastos.ARC Complex

/-- The zero at the centre is the continuation: what their construction does, field by field. -/
structure TheCentreZeroIsTheContinuation : Prop where
  /-- Step 1: their mirror s ↦ 2 − s fixes the real part exactly on Re s = 1. -/
  mirror_axis : ∀ s : ℂ, (Birch1.mirror s).re = s.re ↔ s.re = 1
  /-- Step 1: a zero calls its mirror; the centre of the pair is 1. -/
  zeros_in_pairs : ∀ (Λ : ℂ → ℂ) (ε : ℂ), ε ≠ 0 → (∀ s, Λ (2 - s) = ε * Λ s) → ∀ s,
    (Λ s = 0 ↔ Λ (Birch1.mirror s) = 0) ∧ (s + Birch1.mirror s) / 2 = 1
  /-- Step 1: with the sign −1, the centre is a zero by the sign alone. -/
  sign_forces_centre : ∀ Λ : ℂ → ℂ, (∀ s, Λ (2 - s) = -Λ s) → Λ 1 = 0
  /-- Step 1: with the sign +1, nothing is forced at the centre. -/
  plus_forces_nothing : ∃ Λ : ℂ → ℂ, (∀ s, Λ (2 - s) = Λ s) ∧ Λ 1 ≠ 0
  /-- Step 1: Birch's mirror is Riemann's mirror shifted by one half. -/
  shifted_riemann : ∀ t : ℂ, Birch1.mirror (t + 1 / 2) = (1 - t) + 1 / 2
  /-- Step 2: only the octagon has its central angle at 45°. -/
  only_octagon : ∀ n : ℕ, 360 = 45 * n ↔ n = 8
  /-- Step 2: the rotation by 45° has a single centre. -/
  single_centre : ∀ c z : ℂ, c + exp (((Real.pi / 4 : ℝ) : ℂ) * I) * (z - c) = z ↔ z = c
  /-- Step 2: every count is turns and a face, the 8 kept as 8; the records 28 and 29 sit on
      faces 4 and 5 after three turns. -/
  octagon_helix : ∀ r : ℕ, 0 < r →
    r = 8 * Birch2.turns r + Birch2.face r ∧ 1 ≤ Birch2.face r ∧ Birch2.face r ≤ 8
  records : Birch2.face 28 = 4 ∧ Birch2.turns 28 = 3 ∧ Birch2.face 29 = 5 ∧ Birch2.turns 29 = 3
  /-- Step 2: eight faces and eight angles, 16, the order of ℤ/2 × ℤ/8. -/
  sixteen : Fintype.card (ZMod 2 × ZMod 8) = 16
  /-- Step 2: the first triangle 3-4-5 is the point (12, 36) of the curve of 6. -/
  six_on_its_curve : (36 : ℤ) ^ 2 = 12 ^ 3 - 36 * 12
  /-- Step 3: at the centre, the local factor is the count of the points at its address. -/
  factor_is_count : ∀ p a : ℝ, p ≠ 0 → 1 - a * p⁻¹ + p ^ ((1 : ℝ) - 2 * 1) = (p + 1 - a) / p
  /-- Step 3: under Hasse's bound, the count is never zero. -/
  count_positive : ∀ p a : ℤ, 2 ≤ p → a ^ 2 ≤ 4 * p → 0 < p + 1 - a
  /-- Step 3: the product converges only from 3/2; the centre is one half below. -/
  half_below : (1 : ℝ) / 2 + 1 = 3 / 2 ∧ (3 : ℝ) / 2 - 1 = 1 / 2
  /-- Step 3: the zero at the centre is the sign of the mirror; every finite product of local
      factors at the centre is strictly positive. -/
  zero_is_the_sign : ∀ Λ : ℂ → ℂ, (∀ s, Λ (2 - s) = -Λ s) →
    Λ 1 = 0 ∧ ∀ (S : Finset ℤ) (a : ℤ → ℤ), (∀ p ∈ S, 2 ≤ p ∧ a p ^ 2 ≤ 4 * p) →
      0 < ∏ p ∈ S, (p : ℝ) / ((p : ℝ) + 1 - a p)

/-- The assembly: every field is a theorem already proved. -/
theorem the_centre_zero_is_the_continuation : TheCentreZeroIsTheContinuation where
  mirror_axis := Birch1.mirror_fixes_re_one
  zeros_in_pairs := fun Λ ε hε hfe s => Birch1.zero_calls_its_mirror Λ ε hε hfe s
  sign_forces_centre := Birch1.forced_centre_zero
  plus_forces_nothing := Birch1.no_forced_zero_plus
  shifted_riemann := Birch1.shift_by_half
  only_octagon := Birch2.only_octagon_at_45
  single_centre := Birch2.rotation_single_centre
  octagon_helix := Birch2.octagon_helix
  records := Birch2.records_on_the_bottleneck
  sixteen := Birch2.two_times_eight_card
  six_on_its_curve := Birch2.six_on_its_curve
  factor_is_count := Birch3.euler_factor_at_centre
  count_positive := Birch3.hasse_gives_points
  half_below := Birch3.half_gap
  zero_is_the_sign := Birch3.the_centre_zero_is_the_sign

alias le_zero_du_centre_est_le_prolongement := the_centre_zero_is_the_continuation

end Bastos.ARC.Birch4

#print axioms Bastos.ARC.Birch4.the_centre_zero_is_the_continuation
```


## `birch/BirchStep6.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 6 · The rank is the number of doublings

The author (5 December 2026): « Nothing is proved by piling up; everything is proved by the
structural constraint. »

(a) `square_doubles_the_log`: squaring the scale doubles its logarithm, log X² = 2 log X.
(b) `rank_is_doublings`: if each free turn carries one factor log X, then passing from the scale X
    to the scale X² multiplies the r turns by 2ʳ: (log X²)ʳ / (log X)ʳ = 2ʳ, for every X > 1 and
    every r. The rank is read as the number of doublings under the square of the scale.
(c) `ratio_reads_rank`: the ratio 2ʳ gives back r: 2ʳ = 2ʳ' only when r = r'.
(d) `root_of_the_doubling`: √2 squared is 2: the factor √2 that separates, at the centre, the
    product of the points and the continuation (Goldfeld, 1982) is the root of one doubling, the
    ratio R / r of the two circles of the figure (R² = 2 r²).
-/

namespace Bastos.ARC.Birch6

open Real

/-- (a) Squaring the scale doubles its logarithm. -/
theorem square_doubles_the_log (X : ℝ) : log (X ^ 2) = 2 * log X := by
  rw [Real.log_pow]; norm_num

/-- (b) The r turns, each carrying one factor log X, are multiplied by 2ʳ under the square. -/
theorem rank_is_doublings (X : ℝ) (hX : 1 < X) (r : ℕ) :
    (log (X ^ 2)) ^ r / (log X) ^ r = 2 ^ r := by
  have hl : 0 < log X := Real.log_pos hX
  rw [square_doubles_the_log, mul_pow]
  field_simp

/-- (c) The ratio gives back the rank. -/
theorem ratio_reads_rank (r r' : ℕ) (h : (2 : ℝ) ^ r = 2 ^ r') : r = r' := by
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h)

/-- (d) √2 is the root of one doubling: the ratio of the two circles, R² = 2 r². -/
theorem root_of_the_doubling : Real.sqrt 2 ^ 2 = 2 ∧ ∀ r : ℝ, (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by
  refine ⟨Real.sq_sqrt (by norm_num), fun r => ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]

end Bastos.ARC.Birch6

#print axioms Bastos.ARC.Birch6.square_doubles_the_log
#print axioms Bastos.ARC.Birch6.rank_is_doublings
#print axioms Bastos.ARC.Birch6.ratio_reads_rank
#print axioms Bastos.ARC.Birch6.root_of_the_doubling
```


## `birch/BirchStep8.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 8 · The hub: the half and the + 1

The author (5 December 2026): « It never adds, it returns, one turn higher. » « The empty centre
decides how far their compensation goes down. » « Twice the rise in the descent. »

Counted on 11.a1, 37.a1 and 389.a1 for every prime up to 160 000 (annex C of the memoir): the
count of the points read at p starts from the empty count p + 1; a curve with no turning point
starts below it, near −1/2; and each turning point adds one, at every prime.

(a) `departure_at_half`: the descent y ↦ −1 − y has its centre at −1/2, between two addresses.
(b) `OnePerTurn`: the law « one per turn », written as a definition and filled by nothing here:
    the product B of the counts grows like (log X)ʳ. It is the form in which Birch and
    Swinnerton-Dyer first wrote their conjecture; it is counted, not proved.
(c) `scale_identity`: at every scale X > 1, the passage from X to X² cancels everything except
    the doubling 2ʳ: every constant carried by the curve is above and below, and goes away.
(d) `one_per_turn_doubles`: under the law « one per turn », the product of the counts between the
    scale X and the scale X² tends to 2ʳ. This is a limit, not an identity: it holds for every
    function B that obeys the law, whatever its constant.
(e) `product_gain_is_square_of_curve_gain`: 2ʳ is the square of (√2)ʳ: what the product gains is
    the square of what the curve gains (Néron, 1965, for the curve).
What is not here: a proof of the law « one per turn » for every curve.
-/

namespace Bastos.ARC.Birch8

open Filter Topology

/-- (a) The centre of the descent is at −1/2. -/
theorem departure_at_half (E : ℝ) : -1 - E = E ↔ E = -1 / 2 := by
  constructor <;> intro h <;> linarith

/-- (b) The law « one per turn »: the product of the counts grows like (log X)ʳ.
    Named, counted on three curves, and filled by nothing here. -/
def OnePerTurn (B : ℝ → ℝ) (r : ℕ) : Prop :=
  ∃ C : ℝ, C ≠ 0 ∧ Tendsto (fun X : ℝ => B X / Real.log X ^ r) atTop (𝓝 C)

/-- (c) From the scale X to the scale X², everything cancels except the doubling. -/
theorem scale_identity (B : ℝ → ℝ) (r : ℕ) (X : ℝ) (hX : 1 < X) :
    (B (X ^ 2) / Real.log (X ^ 2) ^ r) / (B X / Real.log X ^ r) * 2 ^ r = B (X ^ 2) / B X := by
  have hL : Real.log X ≠ 0 := (Real.log_pos hX).ne'
  have hLr : Real.log X ^ r ≠ 0 := pow_ne_zero r hL
  have h2 : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have hlog : Real.log (X ^ 2) = 2 * Real.log X := by
    rw [Real.log_pow]; norm_num
  rw [hlog, mul_pow]
  by_cases hB : B X = 0
  · simp [hB]
  · field_simp
    try ring

/-- (d) Under the law « one per turn », the product between X and X² tends to 2ʳ. -/
theorem one_per_turn_doubles (B : ℝ → ℝ) (r : ℕ) (h : OnePerTurn B r) :
    Tendsto (fun X : ℝ => B (X ^ 2) / B X) atTop (𝓝 (2 ^ r)) := by
  obtain ⟨C, hC0, hC⟩ := h
  have hsq : Tendsto (fun X : ℝ => X ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have h1 : Tendsto (fun X : ℝ => B (X ^ 2) / Real.log (X ^ 2) ^ r) atTop (𝓝 C) :=
    hC.comp hsq
  have h2 : Tendsto
      (fun X : ℝ => (B (X ^ 2) / Real.log (X ^ 2) ^ r) / (B X / Real.log X ^ r) * 2 ^ r)
      atTop (𝓝 (C / C * 2 ^ r)) := (h1.div hC hC0).mul_const _
  have hlim : C / C * (2 : ℝ) ^ r = 2 ^ r := by rw [div_self hC0, one_mul]
  rw [hlim] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  exact scale_identity B r X hX

/-- (e) What the product gains is the square of what the curve gains. -/
theorem product_gain_is_square_of_curve_gain (r : ℕ) : (Real.sqrt 2 ^ r) ^ 2 = 2 ^ r := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]

end Bastos.ARC.Birch8

#print axioms Bastos.ARC.Birch8.departure_at_half
#print axioms Bastos.ARC.Birch8.scale_identity
#print axioms Bastos.ARC.Birch8.one_per_turn_doubles
#print axioms Bastos.ARC.Birch8.product_gain_is_square_of_curve_gain
```


## `birch/BirchStep12.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 12 · The spiral closes by projection of scale

The author (5 December 2026): « The spiral closes by projection of scale, at the heart of the
circle. It is a circle that turns with the same proportions, always: one half per rank. »

Nothing closes flat (steps 10 and 11). What closes is the proportion from one scale to the
next. One scale up is X read as X². Write B for a quantity read at the scale X, and r for the
number of circles that do not close (step 9).

The rule of projection: from one scale to the next, B takes the same proportion, 2 per circle:
B (X²) = 2ʳ × B (X), at every scale.

(a) `half_per_rank`: read downwards, it is one half per rank: (1/2)ʳ × B (X²) = B (X).
(b) `projection_keeps_the_form`: under the rule, B divided by the r-th power of the logarithm
    of the scale is the same at X and at X². The form is fixed from scale to scale: this is the
    closure.
(c) `one_rank_per_proportion`: one proportion, one rank. Two numbers of circles that give the
    same proportion on a quantity that is not zero are the same number.
Nothing is assumed beyond what each statement says.

What is not here: that the product of the counts of a curve follows the rule of projection at
every scale. It is counted on three curves (11.a1, 37.a1, 389.a1), not proved.
-/

namespace Bastos.ARC.Birch12

/-- (a) One half per rank, read from the scale above. -/
theorem half_per_rank (B : ℝ → ℝ) (r : ℕ) (h : ∀ X : ℝ, 1 < X → B (X ^ 2) = 2 ^ r * B X)
    (X : ℝ) (hX : 1 < X) : (1 / 2 : ℝ) ^ r * B (X ^ 2) = B X := by
  rw [h X hX, ← mul_assoc, ← mul_pow]
  norm_num

/-- (b) The projection keeps the form from one scale to the next. -/
theorem projection_keeps_the_form (B : ℝ → ℝ) (r : ℕ)
    (h : ∀ X : ℝ, 1 < X → B (X ^ 2) = 2 ^ r * B X) (X : ℝ) (hX : 1 < X) :
    B (X ^ 2) / Real.log (X ^ 2) ^ r = B X / Real.log X ^ r := by
  have h2 : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have hlog : Real.log (X ^ 2) = 2 * Real.log X := by
    rw [Real.log_pow]; norm_num
  rw [h X hX, hlog, mul_pow, mul_div_mul_left _ _ h2]

/-- (c) One proportion, one rank. -/
theorem one_rank_per_proportion (b : ℝ) (hb : b ≠ 0) (r r' : ℕ)
    (h : (2 : ℝ) ^ r * b = 2 ^ r' * b) : r = r' := by
  have h' : (2 : ℝ) ^ r = 2 ^ r' := mul_right_cancel₀ hb h
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h')

end Bastos.ARC.Birch12
```


## `birch/BirchStep14.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib
import BirchStep8

/-!
# Birch and Swinnerton-Dyer, step 14 · The statement, with the curve inside

Until this step the law « one per turn » (step 8) was written for a quantity B and a number r
given from outside. Here both are taken from the curve itself.

A curve W with whole coefficients.
(a) `count`: N_p, the number of points of W read modulo p (the labels of step 11), the point
    at infinity counted.
(b) `product`: the product of the N_p / p over the primes p up to X.
(c) `turningPoints`: r, the number of independent circles that do not close among the
    rational points of W (step 9).
(d) `Statement`: the product follows the law « one per turn » with r = the turning points.
    This is the statement of Birch and Swinnerton-Dyer (1965), in its first form.
(e) `statement_doubles`: if the statement holds for W, then from the scale X to the scale X²
    the product takes the proportion 2 per turning point.
(f) `statement_reads_one_rank`: if the product of W follows the law with r and with r', and
    its proportions are the ones of (e), then r = r'. One curve, one rank.
Nothing is assumed beyond what each statement says.

What is not here: a proof of `Statement W`. It is counted on three curves (11.a1, 37.a1,
389.a1), with the author's reading in the document; Lean has not accepted it.
-/

namespace Bastos.ARC.Birch14

open Filter Topology

/-- (a) N_p: the count of the curve read modulo p, the point at infinity counted. -/
noncomputable def count (W : WeierstrassCurve ℤ) (p : ℕ) : ℕ :=
  Nat.card (WeierstrassCurve.Affine.Point (W.map (Int.castRingHom (ZMod p))))

/-- (b) The product of the counts N_p / p over the primes up to X. -/
noncomputable def product (W : WeierstrassCurve ℤ) (X : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime, (count W p : ℝ) / (p : ℝ)

/-- (c) r: the number of independent circles that do not close among the rational points. -/
noncomputable def turningPoints (W : WeierstrassCurve ℤ) : ℕ :=
  Module.finrank ℤ (WeierstrassCurve.Affine.Point (W.map (Int.castRingHom ℚ)))

/-- (d) The statement: the product follows the law « one per turn », r taken on the curve. -/
def Statement (W : WeierstrassCurve ℤ) : Prop :=
  Bastos.ARC.Birch8.OnePerTurn (product W) (turningPoints W)

/-- (e) Under the statement, the product takes 2 per turning point from X to X². -/
theorem statement_doubles (W : WeierstrassCurve ℤ) (h : Statement W) :
    Tendsto (fun X : ℝ => product W (X ^ 2) / product W X) atTop
      (𝓝 (2 ^ turningPoints W)) :=
  Bastos.ARC.Birch8.one_per_turn_doubles (product W) (turningPoints W) h

/-- (f) One curve, one rank: the law with r and with r' forces r = r'. -/
theorem statement_reads_one_rank (W : WeierstrassCurve ℤ) (r r' : ℕ)
    (h : Bastos.ARC.Birch8.OnePerTurn (product W) r)
    (h' : Bastos.ARC.Birch8.OnePerTurn (product W) r') : r = r' := by
  have t := Bastos.ARC.Birch8.one_per_turn_doubles (product W) r h
  have t' := Bastos.ARC.Birch8.one_per_turn_doubles (product W) r' h'
  have e : (2 : ℝ) ^ r = 2 ^ r' := tendsto_nhds_unique t t'
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast e)

end Bastos.ARC.Birch14

#print axioms Bastos.ARC.Birch14.statement_doubles
#print axioms Bastos.ARC.Birch14.statement_reads_one_rank
```


## `birch/BirchStep15.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib
import BirchStep8
import BirchStep14

/-!
# Birch and Swinnerton-Dyer, step 15 · The link: the square between the circles

The author (5 December 2026): « They cannot be linked: they are one single form. » « It is the
square between the circles, the four pairs of inversions and 360 √2 that make the link. »

One form, read twice. The small circle (radius r) is inside the square; the large circle
(radius R) is around it. The square is between the two.

(a) `square_between_the_circles`: R = √2 × r gives R² = 2 r². The square of the large circle is
    the double of the square of the small one.
(b) `turn_of_the_large_circle`: one turn of the large circle is √2 turns of the small one; in
    degrees of the small circle, 360 √2; and its square is the double: (360 √2)² = 2 × 360².
(c) `four_pairs_of_inversions`: the pairs 1-8, 2-7, 3-6, 4-5 each sum to 9, and their gaps
    7, 5, 3, 1 sum to 16 = 4²: the square.
(d) `one_form_read_twice`: let H be the reading on the curve (the small circle) and B the
    reading by the product (the square of it: B = H²). If H takes √2 per circle from the scale
    X to the scale X², then B takes 2 per circle. The same form, read by the double and by the
    square.
(e) `one_form_on_the_curve`: the same, with the product and the turning points of step 14, on
    the curve itself.
Nothing is assumed beyond what each statement says.

What is not here: that the product of a curve is the square of its reading on the curve
(B = H²), and that this reading takes √2 per circle. (e) takes both as given.
-/

namespace Bastos.ARC.Birch15

open Filter Topology

/-- (a) The square between the circles: R = √2 r, R² = 2 r². -/
theorem square_between_the_circles (r : ℝ) : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]

/-- (b) One turn of the large circle is √2 turns of the small one: 360 √2, whose square
    is the double. -/
theorem turn_of_the_large_circle (r : ℝ) :
    2 * Real.pi * (Real.sqrt 2 * r) = Real.sqrt 2 * (2 * Real.pi * r) ∧
      (360 * Real.sqrt 2) ^ 2 = 2 * 360 ^ 2 := by
  constructor
  · ring
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring

/-- (c) The four pairs of inversions: each sums to 9; the gaps 7, 5, 3, 1 sum to 4². -/
theorem four_pairs_of_inversions :
    (1 + 8 = 9 ∧ 2 + 7 = 9 ∧ 3 + 6 = 9 ∧ 4 + 5 = 9) ∧
      (8 - 1) + (7 - 2) + (6 - 3) + (5 - 4) = 4 ^ 2 := by decide

/-- (d) One form read twice: √2 per circle on the curve is 2 per circle on its square. -/
theorem one_form_read_twice (H B : ℝ → ℝ) (r : ℕ) (hsq : ∀ X : ℝ, B X = H X ^ 2)
    (hH : Tendsto (fun X : ℝ => H (X ^ 2) / H X) atTop (𝓝 (Real.sqrt 2 ^ r))) :
    Tendsto (fun X : ℝ => B (X ^ 2) / B X) atTop (𝓝 (2 ^ r)) := by
  have h2 := hH.pow 2
  rw [Bastos.ARC.Birch8.product_gain_is_square_of_curve_gain r] at h2
  refine h2.congr (fun X => ?_)
  simp only [hsq, div_pow]

/-- (e) The same on the curve: product and turning points of step 14. -/
theorem one_form_on_the_curve (W : WeierstrassCurve ℤ) (H : ℝ → ℝ)
    (hsq : ∀ X : ℝ, Bastos.ARC.Birch14.product W X = H X ^ 2)
    (hH : Tendsto (fun X : ℝ => H (X ^ 2) / H X) atTop
      (𝓝 (Real.sqrt 2 ^ Bastos.ARC.Birch14.turningPoints W))) :
    Tendsto (fun X : ℝ => Bastos.ARC.Birch14.product W (X ^ 2) / Bastos.ARC.Birch14.product W X)
      atTop (𝓝 (2 ^ Bastos.ARC.Birch14.turningPoints W)) :=
  one_form_read_twice H (Bastos.ARC.Birch14.product W) (Bastos.ARC.Birch14.turningPoints W) hsq hH

end Bastos.ARC.Birch15

#print axioms Bastos.ARC.Birch15.one_form_read_twice
#print axioms Bastos.ARC.Birch15.one_form_on_the_curve
```


## `birch/BirchStep16.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib
import BirchStep8
import BirchStep14

/-!
# Birch and Swinnerton-Dyer, step 16 · The reading on the curve, as an object

The trial of 5 December 2026 (branch `birch-essai`) applied the link of step 15 to the curve.
Lean asked for three things: the reading H, « the product is the square of H », and « H takes
√2 per turning point ». This step fills the first, and writes the second in the author's form:
« the same proportions, always », not a rigid equality.

(a) `reading`: H, the number of rational points of the curve whose abscissa is written with
    whole numbers up to X (numerator and denominator), the point at infinity counted. It is
    taken on the curve itself (the small circle).
(b) `reading_ne_zero`: the reading is never zero: the point at infinity is always there.
(c) `one_form_same_proportion`: if B keeps a fixed proportion to the square of H (B / H² tends
    to C, C not zero), and H takes √2 per circle from the scale X to the scale X², then B takes
    2 per circle.
(d) `one_form_on_the_curve`: the same with the product of step 14, the reading (a) and the
    turning points of the curve.
Nothing is assumed beyond what each statement says.

What is not here: the two hypotheses of (d). The second is Néron's theorem (1965). The first,
« the product keeps a fixed proportion to the square of the reading », is the author's
« one single form »; it is counted on three curves, and Lean has not accepted it.
-/

namespace Bastos.ARC.Birch16

open Filter Topology

/-- (a) The reading on the curve: rational points with abscissa written up to X, plus the
    point at infinity. -/
noncomputable def reading (W : WeierstrassCurve ℤ) (X : ℝ) : ℝ :=
  (Set.ncard {P : WeierstrassCurve.Affine.Point (W.map (Int.castRingHom ℚ)) |
    ∃ (x y : ℚ) (h : WeierstrassCurve.Affine.Nonsingular (W.map (Int.castRingHom ℚ)) x y),
      P = WeierstrassCurve.Affine.Point.some x y h ∧
        ((|x.num| : ℤ) : ℝ) ≤ X ∧ ((x.den : ℕ) : ℝ) ≤ X} : ℝ) + 1

/-- (b) The reading is never zero. -/
theorem reading_ne_zero (W : WeierstrassCurve ℤ) (X : ℝ) : reading W X ≠ 0 := by
  unfold reading
  positivity

/-- (c) One form, the same proportions: √2 per circle on H is 2 per circle on B. -/
theorem one_form_same_proportion (H B : ℝ → ℝ) (r : ℕ) (C : ℝ) (hC : C ≠ 0)
    (hpos : ∀ X : ℝ, H X ≠ 0)
    (hprop : Tendsto (fun X : ℝ => B X / H X ^ 2) atTop (𝓝 C))
    (hH : Tendsto (fun X : ℝ => H (X ^ 2) / H X) atTop (𝓝 (Real.sqrt 2 ^ r))) :
    Tendsto (fun X : ℝ => B (X ^ 2) / B X) atTop (𝓝 (2 ^ r)) := by
  have hsq : Tendsto (fun X : ℝ => X ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have h1 : Tendsto (fun X : ℝ => B (X ^ 2) / H (X ^ 2) ^ 2) atTop (𝓝 C) := hprop.comp hsq
  have h3 : Tendsto
      (fun X : ℝ => (B (X ^ 2) / H (X ^ 2) ^ 2) / (B X / H X ^ 2) * (H (X ^ 2) / H X) ^ 2)
      atTop (𝓝 (C / C * (Real.sqrt 2 ^ r) ^ 2)) := (h1.div hprop hC).mul (hH.pow 2)
  have hlim : C / C * (Real.sqrt 2 ^ r) ^ 2 = 2 ^ r := by
    rw [div_self hC, one_mul, Bastos.ARC.Birch8.product_gain_is_square_of_curve_gain r]
  rw [hlim] at h3
  refine h3.congr (fun X => ?_)
  have hX := hpos X
  have hX2 := hpos (X ^ 2)
  by_cases hB : B X = 0
  · simp [hB]
  · field_simp

/-- (d) The same on the curve: product, reading and turning points all taken on W. -/
theorem one_form_on_the_curve (W : WeierstrassCurve ℤ) (C : ℝ) (hC : C ≠ 0)
    (hprop : Tendsto (fun X : ℝ => Bastos.ARC.Birch14.product W X / reading W X ^ 2)
      atTop (𝓝 C))
    (hH : Tendsto (fun X : ℝ => reading W (X ^ 2) / reading W X) atTop
      (𝓝 (Real.sqrt 2 ^ Bastos.ARC.Birch14.turningPoints W))) :
    Tendsto (fun X : ℝ => Bastos.ARC.Birch14.product W (X ^ 2) / Bastos.ARC.Birch14.product W X)
      atTop (𝓝 (2 ^ Bastos.ARC.Birch14.turningPoints W)) :=
  one_form_same_proportion (reading W) (Bastos.ARC.Birch14.product W)
    (Bastos.ARC.Birch14.turningPoints W) C hC (reading_ne_zero W) hprop hH

end Bastos.ARC.Birch16

#print axioms Bastos.ARC.Birch16.reading_ne_zero
#print axioms Bastos.ARC.Birch16.one_form_same_proportion
#print axioms Bastos.ARC.Birch16.one_form_on_the_curve
```


## `figure/Base19.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib
import Adresse

/-!
# The base 1-9, once and for all

The author (5 December 2026): « Base 10 does not exist. It is 1-9-1. »

Every whole number is written in one way, and only one, with the nine digits 1 to 9 and no 0:
n = d₀ + 9 d₁ + 9² d₂ + …, each dᵢ from 1 to 9. The 9 is kept as 9; it closes the turn and is
never written as 0. Ten is not a base: 10 = 1 + 9 × 1, one closed turn and the 1 that returns,
1-9-1. (ARC corpus, Volume 4, V4.9.4; dossier *Modulo* v2.1, 2.3.)

(a) `value_digits`: the writing gives the number back.
(b) `digits_valid`, `no_zero`: every digit is between 1 and 9; no 0 is ever written.
(c) `writing_unique`: two writings with digits 1 to 9 of the same number are the same writing.
(d) `base_one_nine`: every number has exactly one writing in 1 to 9.
(e) `ten_is_one_nine_one`: 10 is written 1, 1: one turn of 9 between two 1s. 9 is written 9,
    18 is written 9, 1, 81 is written 9, 8, and 2026 is written 1, 9, 6, 2 (lowest place first).
-/

namespace Bastos.ARC.Base19

/-- The address in the turn, from 1 to 9, the 9 kept as 9: found by subtraction alone
    (`Adresse.lean`; no modulo since 6 December 2026). -/
def addr (n : ℕ) : ℕ := Bastos.ARC.Adresse.address 9 n

/-- n = 9 × turns + address, the address from 1 to 9. -/
theorem addr_spec (n : ℕ) (hn : 0 < n) :
    n = 9 * Bastos.ARC.Adresse.turns 9 n + addr n ∧ 1 ≤ addr n ∧ addr n ≤ 9 :=
  ⟨Bastos.ARC.Adresse.helix 9 n, Bastos.ARC.Adresse.address_bounds 9 n (by omega) hn⟩

/-- The value of a writing, lowest place first. -/
def value : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 9 * value ds

/-- A writing in 1 to 9. -/
def Valid (ds : List ℕ) : Prop := ∀ d ∈ ds, 1 ≤ d ∧ d ≤ 9

/-- The writing of n in 1 to 9: the address, then the turns written in turn. -/
def digits : ℕ → List ℕ
  | 0 => []
  | k + 1 => addr (k + 1) :: digits ((k + 1 - addr (k + 1)) / 9)
decreasing_by
  have h := addr_spec (k + 1) (by omega); omega

theorem addr_bounds (n : ℕ) (hn : 0 < n) : 1 ≤ addr n ∧ addr n ≤ 9 := (addr_spec n hn).2

/-- (a) The writing gives the number back. -/
theorem value_digits (n : ℕ) : value (digits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [digits, value]
    | succ k =>
      have hs := addr_spec (k + 1) (by omega)
      have hlt : (k + 1 - addr (k + 1)) / 9 < k + 1 := by omega
      rw [digits, value, ih _ hlt]
      omega

/-- (b) Every digit is between 1 and 9. -/
theorem digits_valid (n : ℕ) : Valid (digits n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [digits, Valid]
    | succ k =>
      have hs := addr_spec (k + 1) (by omega)
      have hlt : (k + 1 - addr (k + 1)) / 9 < k + 1 := by omega
      rw [digits]
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact addr_bounds _ (by omega)
      · exact ih _ hlt d hd

/-- (b) No 0 is ever written. -/
theorem no_zero (n : ℕ) : 0 ∉ digits n := fun h => by
  have := (digits_valid n) 0 h; omega

/-- (c) Two writings in 1 to 9 of the same number are the same writing. -/
theorem writing_unique : ∀ (ds es : List ℕ), Valid ds → Valid es → value ds = value es → ds = es
  | [], [], _, _, _ => rfl
  | [], e :: es, _, he, h => by
      have := he e (List.mem_cons_self ..); simp [value] at h; omega
  | d :: ds, [], hd, _, h => by
      have := hd d (List.mem_cons_self ..); simp [value] at h; omega
  | d :: ds, e :: es, hd, he, h => by
      have h1 := hd d (List.mem_cons_self ..)
      have h2 := he e (List.mem_cons_self ..)
      simp only [value] at h
      have hde : d = e := by omega
      have hv : value ds = value es := by omega
      rw [hde, writing_unique ds es (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        (fun x hx => he x (List.mem_cons_of_mem _ hx)) hv]

/-- (d) Every number has exactly one writing in 1 to 9. -/
theorem base_one_nine (n : ℕ) : ∃! ds : List ℕ, Valid ds ∧ value ds = n :=
  ⟨digits n, ⟨digits_valid n, value_digits n⟩, fun es ⟨hv, he⟩ =>
    writing_unique es (digits n) hv (digits_valid n) (by rw [he, value_digits])⟩

/-- The writing of n is the only valid writing of value n. -/
theorem digits_eq (n : ℕ) (ds : List ℕ) (hv : Valid ds) (h : value ds = n) : digits n = ds :=
  writing_unique _ _ (digits_valid n) hv (by rw [value_digits, h])

/-- (e) Ten is 1-9-1; the closure 9 stays 9. -/
theorem ten_is_one_nine_one :
    digits 10 = [1, 1] ∧ digits 9 = [9] ∧ digits 18 = [9, 1] ∧ digits 81 = [9, 8] ∧
    digits 2026 = [1, 9, 6, 2] := by
  refine ⟨digits_eq _ _ ?_ ?_, digits_eq _ _ ?_ ?_, digits_eq _ _ ?_ ?_, digits_eq _ _ ?_ ?_,
    digits_eq _ _ ?_ ?_⟩ <;>
  first
  | (intro d hd; simp at hd; omega)
  | simp [value]

end Bastos.ARC.Base19

#print axioms Bastos.ARC.Base19.value_digits
#print axioms Bastos.ARC.Base19.writing_unique
#print axioms Bastos.ARC.Base19.base_one_nine
#print axioms Bastos.ARC.Base19.no_zero
#print axioms Bastos.ARC.Base19.ten_is_one_nine_one
```


## `figure/BijectiveBase.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib
import Adresse

/-!
# Bijective base-b numeration: every number written with the digits 1 to b, without 0

For every base b ≥ 1, every natural number has exactly one writing n = d₀ + b d₁ + b² d₂ + …
with every digit dᵢ between 1 and b. No digit 0 is used; the last digit b closes the turn and is
kept as b. This is the classical bijective (or zeroless) numeration (Foster, 1947; Smullyan, 1961);
Mathlib's `Nat.digits` uses the digits 0 to b − 1 instead. The case b = 9 is the base 1-9 of the
ARC corpus (`Bastos.ARC.Base19`), where 10 = 1 + 9 × 1 is written 1, 1.

The construction follows Euclid, *Elements* VII.1–2: when b measures n, the last digit is b;
no zero is written. (Added 5 December 2026.)

* `BijectiveBase.value_digits`: the writing gives the number back.
* `BijectiveBase.digits_valid`: every digit lies between 1 and b.
* `BijectiveBase.writing_unique`: two writings with digits 1 to b of the same number coincide.
* `BijectiveBase.exists_unique_writing`: existence and uniqueness.
-/

namespace Bastos.ARC.BijectiveBase

variable {b : ℕ}

/-- The last digit, from 1 to b: when b measures n, the digit is b, never 0. It is the address
    on the circle of b, found by subtraction alone (`Adresse.lean`; no modulo since
    6 December 2026). -/
def lastDigit (b n : ℕ) : ℕ := Bastos.ARC.Adresse.address b n

/-- The value of a writing in base b, lowest place first. -/
def value (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + b * value b ds

/-- A writing with digits 1 to b. -/
def Valid (b : ℕ) (ds : List ℕ) : Prop := ∀ d ∈ ds, 1 ≤ d ∧ d ≤ b

theorem lastDigit_bounds (hb : 1 ≤ b) (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ lastDigit b n ∧ lastDigit b n ≤ b :=
  Bastos.ARC.Adresse.address_bounds b n (by omega) (by omega)

theorem step_lt (hb : 1 ≤ b) (k : ℕ) : (k + 1 - lastDigit b (k + 1)) / b < k + 1 :=
  lt_of_le_of_lt (Nat.div_le_self _ _)
    (by have := (lastDigit_bounds hb (k + 1) (by omega)).1; omega)

theorem step_eq (hb : 1 ≤ b) (n : ℕ) (hn : 1 ≤ n) :
    lastDigit b n + b * ((n - lastDigit b n) / b) = n := by
  have hx := Bastos.ARC.Adresse.helix b n
  have e : n - lastDigit b n = b * Bastos.ARC.Adresse.turns b n := by
    unfold lastDigit; omega
  rw [e, Nat.mul_div_cancel_left _ (by omega)]
  unfold lastDigit; omega

/-- The writing of n with digits 1 to b. -/
def digits (b : ℕ) (hb : 1 ≤ b) : ℕ → List ℕ
  | 0 => []
  | k + 1 => lastDigit b (k + 1) :: digits b hb ((k + 1 - lastDigit b (k + 1)) / b)
decreasing_by exact step_lt hb k

/-- The writing gives the number back. -/
theorem value_digits (hb : 1 ≤ b) (n : ℕ) : value b (digits b hb n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [digits, value]
    | succ k =>
      rw [digits, value, ih _ (step_lt hb k)]
      exact step_eq hb (k + 1) (by omega)

/-- Every digit lies between 1 and b. -/
theorem digits_valid (hb : 1 ≤ b) (n : ℕ) : Valid b (digits b hb n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [digits, Valid]
    | succ k =>
      rw [digits]
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact lastDigit_bounds hb _ (by omega)
      · exact ih _ (step_lt hb k) d hd

/-- Two writings with digits 1 to b of the same number coincide. -/
theorem writing_unique (hb : 1 ≤ b) :
    ∀ (ds es : List ℕ), Valid b ds → Valid b es → value b ds = value b es → ds = es
  | [], [], _, _, _ => rfl
  | [], e :: es, _, he, h => by
      have := he e (List.mem_cons_self ..); simp [value] at h; omega
  | d :: ds, [], hd, _, h => by
      have := hd d (List.mem_cons_self ..); simp [value] at h; omega
  | d :: ds, e :: es, hd, he, h => by
      have h1 := hd d (List.mem_cons_self ..)
      have h2 := he e (List.mem_cons_self ..)
      simp only [value] at h
      have key : value b ds = value b es := by
        rcases lt_trichotomy (value b ds) (value b es) with hlt | heq | hgt
        · have : b * value b ds + b ≤ b * value b es := by
            have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hlt); rw [Nat.mul_succ] at this; exact this
          omega
        · exact heq
        · have : b * value b es + b ≤ b * value b ds := by
            have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hgt); rw [Nat.mul_succ] at this; exact this
          omega
      have hde : d = e := by rw [key] at h; omega
      rw [hde, writing_unique hb ds es (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        (fun x hx => he x (List.mem_cons_of_mem _ hx)) key]

/-- Existence and uniqueness of the writing with digits 1 to b. -/
theorem exists_unique_writing (hb : 1 ≤ b) (n : ℕ) : ∃! ds : List ℕ, Valid b ds ∧ value b ds = n :=
  ⟨digits b hb n, ⟨digits_valid hb n, value_digits hb n⟩, fun es ⟨hv, he⟩ =>
    writing_unique hb es (digits b hb n) hv (digits_valid hb n) (by rw [he, value_digits])⟩

end Bastos.ARC.BijectiveBase

#print axioms Bastos.ARC.BijectiveBase.value_digits
#print axioms Bastos.ARC.BijectiveBase.writing_unique
#print axioms Bastos.ARC.BijectiveBase.exists_unique_writing
```


## `figure/Code163.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# The code 1-9-1: 163 in Pascal's row of the closure, and 189 in volume

The author (5 December 2026): « 1-9-1 is two turns, involution and evolution. 189 is 18(9).
1-9-1 is the code 163, in Pascal. »

(a) `row_nine`: Pascal's row 9 is 1, 9, 36, 84, 126, 126, 84, 36, 9, 1; it opens on 1-9 and closes
    on 9-1; its two middle cases are equal, the centre falls between them at 4.5.
(b) `code_163`: the half-row up to the empty centre, read one case in two: 1 + 36 + 126 = 163 and
    9 + 84 = 93; together 256 = 2⁸, apart 70 = C(8, 4), the summit of row 8.
(c) `code_163_is_half_turn_plus_delfine`: 163 = 2⁷ + 35 and 93 = 2⁷ − 35, with 35 = C(7, 3) = 5 × 7,
    the centre of row 7 and the first delfine.
(d) `two_turns`: 163 = 2 × 9² + 1 = 9 × 18 + 1, its digits read 1 | 6 + 3 = 9 | root 1: the code
    1-9-1; and 189 = 18 × 9 + 27 = 9 × 21, with 18 = 9 + 9 the two turns.
(e) `volume_189`: 189 = 4³ + 5³ = 27 × 7 = 6³ − 3³ = T(5)² − T(3)²; for every pair a, 9 − a,
    a³ + (9 − a)³ = 27 (a² − 9a + 27), and the bottleneck of the cubes is the centre pair 4-5.
-/

namespace Bastos.ARC.Code163

/-- (a) Pascal's row of the closure. -/
theorem row_nine :
    (List.range 10).map (Nat.choose 9) = [1, 9, 36, 84, 126, 126, 84, 36, 9, 1] := by decide

/-- (b) The half-row up to the empty centre, read one case in two. -/
theorem code_163 :
    Nat.choose 9 0 + Nat.choose 9 2 + Nat.choose 9 4 = 163 ∧
    Nat.choose 9 1 + Nat.choose 9 3 = 93 ∧
    163 + 93 = 2 ^ 8 ∧ 163 - 93 = Nat.choose 8 4 := by decide

/-- (c) 163 is the half-turn 2⁷ plus the first delfine 35, the centre of row 7. -/
theorem code_163_is_half_turn_plus_delfine :
    163 = 2 ^ 7 + Nat.choose 7 3 ∧ 93 = 2 ^ 7 - Nat.choose 7 3 ∧ Nat.choose 7 3 = 5 * 7 := by
  decide

/-- (d) Two turns: 163 = 2 × 9² + 1 = 9 × 18 + 1, digits 1 | 6 + 3 | root 1. -/
theorem two_turns :
    163 = 2 * 9 ^ 2 + 1 ∧ 163 = 9 * 18 + 1 ∧ 6 + 3 = 9 ∧ 1 + 6 + 3 = 9 + 1 ∧
    189 = 9 * 21 ∧ 18 = 9 + 9 := by decide

/-- (e) 189 in volume: the centre pair in cubes, the axis in cubes, Nicomachus' step. -/
theorem volume_189 :
    4 ^ 3 + 5 ^ 3 = 189 ∧ 27 * 7 = 189 ∧ 6 ^ 3 - 3 ^ 3 = 189 ∧
    (5 * 6 / 2) ^ 2 - (3 * 4 / 2) ^ 2 = 189 := by decide

/-- (e) The hourglass of the cubes: a³ + (9 − a)³ = 27 (a² − 9a + 27). -/
theorem hourglass (a : ℤ) : a ^ 3 + (9 - a) ^ 3 = 27 * (a ^ 2 - 9 * a + 27) := by ring

/-- (e) The bottleneck: on the pairs 1-8, 2-7, 3-6, 4-5, the factor falls 19, 13, 9, 7. -/
theorem bottleneck :
    ((1 : ℤ) ^ 2 - 9 * 1 + 27, (2 : ℤ) ^ 2 - 9 * 2 + 27, (3 : ℤ) ^ 2 - 9 * 3 + 27,
      (4 : ℤ) ^ 2 - 9 * 4 + 27) = (19, 13, 9, 7) := by norm_num

end Bastos.ARC.Code163

#print axioms Bastos.ARC.Code163.row_nine
#print axioms Bastos.ARC.Code163.code_163
#print axioms Bastos.ARC.Code163.code_163_is_half_turn_plus_delfine
#print axioms Bastos.ARC.Code163.two_turns
#print axioms Bastos.ARC.Code163.volume_189
#print axioms Bastos.ARC.Code163.hourglass
#print axioms Bastos.ARC.Code163.bottleneck
```


## `figure/Octet.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# The octet theorem

ARC corpus, Volume 2, chapter 10 (*The Octet Rule as Arithmetic Necessity*, v6.0, March 2026),
É 10.3, É 10.5, É 10.7.

(a) `octet_theorem`: every subset of 1 to 9 that closes entirely by pairs under x ↦ 9 − x lies in
    1 to 8, so has at most eight elements; 1 to 8 itself closes, with exactly four pairs. The 9
    cannot take part: its partner would be 0, which is not in the system. Eight is the largest
    set closed by complete inversion pairs under the closure 9.
(b) `bipolarity`: no element is its own partner (that would require 4.5), and x ↦ 9 − x is its
    own inverse on 1 to 8.
(c) `pivot_unique`: turning 1 to 8 around a pivot p, the spheres of the two members of every pair
    coincide exactly when p = 4.5.
(d) `four_shells`: four shells of radii 0.5, 1.5, 2.5, 3.5, one pair each: 4 × 2 = 8.
Chemistry (F): Abegg (1904), v⁺ + v⁻ = 8; Lewis (1916), the cubic atom and the shared pair.
-/

namespace Bastos.ARC.Octet

/-- (a) The octet theorem. -/
theorem octet_theorem :
    (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 9 → (∀ x ∈ S, 1 ≤ 9 - x ∧ 9 - x ∈ S) →
        S ⊆ Finset.Icc 1 8 ∧ S.card ≤ 8) ∧
    (∀ x ∈ Finset.Icc 1 8, 9 - x ∈ Finset.Icc 1 8) ∧
    ((Finset.Icc 1 8).filter (fun x => x < 9 - x)).card = 4 ∧
    (Finset.Icc 1 8).card = 8 := by
  refine ⟨fun S hS hpair => ?_, by decide, by decide, by decide⟩
  have hsub : S ⊆ Finset.Icc 1 8 := by
    intro x hx
    have h19 := Finset.mem_Icc.mp (hS hx)
    have h1 := (hpair x hx).1
    exact Finset.mem_Icc.mpr ⟨h19.1, by omega⟩
  exact ⟨hsub, by simpa using Finset.card_le_card hsub⟩

/-- (b) Bipolarity: no element is its own partner, and the pairing is its own inverse. -/
theorem bipolarity : (∀ x : ℕ, x + x ≠ 9) ∧ (∀ x : ℕ, x ≤ 9 → 9 - (9 - x) = x) :=
  ⟨fun x => by omega, fun x h => by omega⟩

/-- (c) The spheres of every pair coincide exactly when the pivot is 4.5. -/
theorem pivot_unique (p : ℝ) : (∀ x : ℝ, |x - p| = |9 - x - p|) ↔ p = 9 / 2 := by
  constructor
  · intro h
    have h1 := h 1
    rcases abs_eq_abs.mp h1 with h2 | h2 <;> linarith
  · rintro rfl x
    rw [show 9 - x - 9 / 2 = -(x - 9 / 2) by ring, abs_neg]

/-- (d) Four shells, one pair each. -/
theorem four_shells :
    ((4 : ℝ) - 9 / 2 = -(1 / 2) ∧ (3 : ℝ) - 9 / 2 = -(3 / 2) ∧ (2 : ℝ) - 9 / 2 = -(5 / 2) ∧
      (1 : ℝ) - 9 / 2 = -(7 / 2)) ∧ 4 * 2 = 8 := by
  norm_num

end Bastos.ARC.Octet

#print axioms Bastos.ARC.Octet.octet_theorem
#print axioms Bastos.ARC.Octet.bipolarity
#print axioms Bastos.ARC.Octet.pivot_unique
#print axioms Bastos.ARC.Octet.four_shells
```


## `figure/FigureMeasures.lean`

```lean
/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib
import Adresse

/-!
# The measures of the Founding Figure

ARC corpus, *La Figure fondamentale* v2.8, sections 2.7 and 2.7 bis; Volume 2, chapter 5;
*The Geometric Origin of Physical Units* v1.6 (March 2026). Companion of the Lean file of the
Figure itself (two circles, the square, √2, the fold ½, Tsirelson 2√2).

Each regular polygon from the triangle to the nonagon reads a measure in the relation of its two
circles: the inscribed circle (radius r) and the circumscribed circle (radius R), with
r / R = cos(π / n).

(a) `triangle_ratio`: for the triangle, r / R = 1/2, the fold k_arc.
(b) `triangle_unique`: the triangle is the only polygon with r / R = 1/2 (every n ≥ 4 is above).
(c) `square_ratio`, `square_ratio_sq`: for the square, r / R = √2/2, and (r / R)² = 1/2.
(d) `pentagon_ratio`: for the pentagon, r / R = (1 + √5)/4 = Φ/2.
(e) `hexagon_ratio`, `hexagon_side`: for the hexagon, r / R = √3/2, and the side equals R.
(f) `hexagon_unique`: the hexagon is the only polygon whose side equals R.
(g) `ratios_increase`: the ratios increase strictly with n and stay below 1: the two circles
    never meet at finite n.
(h) `full_turns`: six triangles and four squares close the turn: 6 × 60 = 4 × 90 = 360.
(i) `angle_sum_on_axis`: with the triangle's own angle as unit (the turn is 6), the angle sum of
    an n-gon is 3 (n − 2): it lands on the axis 3-6-9, never on a rail. In degrees, 180 (n − 2)
    has root 9.
(j) `closed_forms_on_axis`: central and vertex angles of the triangle, square, pentagon, hexagon
    and octagon are multiples of 3; the heptagon's central angle is not a whole number of degrees;
    the nonagon's angles 40 and 140 have roots 4 and 5, the pair of the centre.
The assignment of units (second, degree, radian, metre) to these polygons is the author's
reading (L); the relations themselves are proved here.
-/

namespace Bastos.ARC.FigureMeasures

open Real

/-- The ratio of the inscribed to the circumscribed radius of the regular n-gon. -/
noncomputable def ratio (n : ℕ) : ℝ := cos (π / n)

/-- (a) The triangle: r / R = 1/2. -/
theorem triangle_ratio : ratio 3 = 1 / 2 := by
  simp [ratio, cos_pi_div_three]

/-- (b) Every polygon with n ≥ 4 has r / R strictly above 1/2. -/
theorem above_half (n : ℕ) (hn : 4 ≤ n) : 1 / 2 < ratio n := by
  have hn' : (3 : ℝ) < n := by exact_mod_cast (show 3 < n by omega)
  have hpos : (0 : ℝ) < n := by linarith
  have h1 : π / (n : ℝ) < π / 3 := by gcongr
  have h0 : 0 ≤ π / (n : ℝ) := div_nonneg pi_pos.le hpos.le
  have h2 : π / 3 ≤ π := by linarith [pi_pos]
  have := cos_lt_cos_of_nonneg_of_le_pi h0 h2 h1
  rw [cos_pi_div_three] at this
  simpa [ratio] using this

/-- (b) The triangle is the only polygon with r / R = 1/2. -/
theorem triangle_unique (n : ℕ) (hn : 3 ≤ n) : ratio n = 1 / 2 ↔ n = 3 := by
  constructor
  · intro h
    by_contra hne
    have := above_half n (by omega)
    linarith
  · rintro rfl; exact triangle_ratio

/-- (c) The square: r / R = √2/2. -/
theorem square_ratio : ratio 4 = √2 / 2 := by
  simp [ratio, cos_pi_div_four]

/-- (c) The square: (r / R)² = 1/2, the disc equals the annulus. -/
theorem square_ratio_sq : ratio 4 ^ 2 = 1 / 2 := by
  rw [square_ratio, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- (d) The pentagon: r / R = (1 + √5)/4, half the golden ratio. -/
theorem pentagon_ratio : ratio 5 = (1 + √5) / 4 := by
  simp [ratio, cos_pi_div_five]

/-- (e) The hexagon: r / R = √3/2. -/
theorem hexagon_ratio : ratio 6 = √3 / 2 := by
  simp [ratio, cos_pi_div_six]

/-- The side of the regular n-gon inscribed in a circle of radius 1. -/
noncomputable def side (n : ℕ) : ℝ := 2 * sin (π / n)

/-- (e) The hexagon: its side equals the radius. -/
theorem hexagon_side : side 6 = 1 := by
  simp [side, sin_pi_div_six]

/-- (f) The hexagon is the only polygon whose side equals the radius. -/
theorem hexagon_unique (n : ℕ) (hn : 3 ≤ n) : side n = 1 ↔ n = 6 := by
  constructor
  · intro h
    have hs : sin (π / n) = 1 / 2 := by simp [side] at h; linarith
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- n < 6: π/6 < π/n ≤ π/3 ≤ π/2, so sin(π/n) > 1/2
      have hn' : (n : ℝ) < 6 := by exact_mod_cast hlt
      have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : π / 6 < π / (n : ℝ) := by gcongr
      have h2 : π / (n : ℝ) ≤ π / 2 := by
        have : π / (n : ℝ) ≤ π / 3 := by gcongr
        linarith [pi_pos]
      have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) h2 h1
      rw [sin_pi_div_six] at this; linarith
    · -- n > 6: π/n < π/6, so sin(π/n) < 1/2
      have hn' : (6 : ℝ) < n := by exact_mod_cast hgt
      have h1 : π / (n : ℝ) < π / 6 := by gcongr
      have h0 : -(π / 2) ≤ π / (n : ℝ) := by
        have : 0 ≤ π / (n : ℝ) := div_nonneg pi_pos.le hpos.le
        linarith [pi_pos]
      have := sin_lt_sin_of_lt_of_le_pi_div_two h0 (by linarith [pi_pos]) h1
      rw [sin_pi_div_six] at this; linarith
  · rintro rfl; exact hexagon_side

/-- (g) The ratios increase strictly with n and stay below 1. -/
theorem ratios_increase (n : ℕ) (hn : 2 ≤ n) : ratio n < ratio (n + 1) ∧ ratio (n + 1) < 1 := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpos' : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hlt : (n : ℝ) < (n : ℝ) + 1 := by linarith
  have h1 : π / ((n : ℝ) + 1) < π / (n : ℝ) := by gcongr
  have h0 : 0 ≤ π / ((n : ℝ) + 1) := div_nonneg pi_pos.le hpos'.le
  have h2 : π / (n : ℝ) ≤ π := by
    rw [div_le_iff₀ hpos]
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [pi_pos]
  refine ⟨?_, ?_⟩
  · have := cos_lt_cos_of_nonneg_of_le_pi h0 h2 h1
    simpa [ratio, Nat.cast_add, Nat.cast_one] using this
  · have hp : 0 < π / ((n : ℝ) + 1) := div_pos pi_pos hpos'
    have hle : π / ((n : ℝ) + 1) ≤ π := by
      rw [div_le_iff₀ hpos']; nlinarith [pi_pos]
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hle hp
    simpa [ratio, Nat.cast_add, Nat.cast_one] using this

/-- (h) Six triangles and four squares close the turn. -/
theorem full_turns : 6 * 60 = 360 ∧ 4 * 90 = 360 ∧ 3 * 120 = 360 := by norm_num

/-- (i) The angle sum lands on the axis: in the triangle's unit it is 3 (n − 2); in degrees,
    180 (n − 2) is a multiple of 9. -/
theorem angle_sum_on_axis (n : ℕ) : 3 ∣ 3 * (n - 2) ∧ 9 ∣ 180 * (n - 2) :=
  ⟨dvd_mul_right 3 _, Dvd.dvd.mul_right (by norm_num) _⟩

/-- The digital root, with 9 kept as 9: the address on the circle of 9 (`Adresse.lean`). -/
def droot (n : ℕ) : ℕ := Bastos.ARC.Adresse.address 9 n

/-- (j) The closed forms turn on the axis; the 7 does not close in degrees; the nonagon's angles
    land on the pair of the centre, 4 and 5. -/
theorem closed_forms_on_axis :
    (3 ∣ 120 ∧ 3 ∣ 60) ∧ (3 ∣ 90) ∧ (3 ∣ 72 ∧ 3 ∣ 108) ∧ (3 ∣ 45 ∧ 3 ∣ 135) ∧
    ¬ (7 ∣ 360) ∧ (360 / 9 = 40 ∧ 180 - 40 = 140 ∧ droot 40 = 4 ∧ droot 140 = 5) := by
  decide

/-- The measures, gathered. -/
structure TheMeasures : Prop where
  triangle : ratio 3 = 1 / 2
  triangle_only : ∀ n : ℕ, 3 ≤ n → (ratio n = 1 / 2 ↔ n = 3)
  square : ratio 4 ^ 2 = 1 / 2
  pentagon : ratio 5 = (1 + √5) / 4
  hexagon : ratio 6 = √3 / 2
  hexagon_only : ∀ n : ℕ, 3 ≤ n → (side n = 1 ↔ n = 6)
  increasing : ∀ n : ℕ, 2 ≤ n → ratio n < ratio (n + 1) ∧ ratio (n + 1) < 1
  turns : 6 * 60 = 360 ∧ 4 * 90 = 360 ∧ 3 * 120 = 360

theorem the_measures : TheMeasures where
  triangle := triangle_ratio
  triangle_only := triangle_unique
  square := square_ratio_sq
  pentagon := pentagon_ratio
  hexagon := hexagon_ratio
  hexagon_only := hexagon_unique
  increasing := ratios_increase
  turns := full_turns

end Bastos.ARC.FigureMeasures

#print axioms Bastos.ARC.FigureMeasures.triangle_unique
#print axioms Bastos.ARC.FigureMeasures.square_ratio_sq
#print axioms Bastos.ARC.FigureMeasures.pentagon_ratio
#print axioms Bastos.ARC.FigureMeasures.hexagon_unique
#print axioms Bastos.ARC.FigureMeasures.ratios_increase
#print axioms Bastos.ARC.FigureMeasures.closed_forms_on_axis
#print axioms Bastos.ARC.FigureMeasures.the_measures
```

# Annexe C. Corrections et évolution

Rien n'est effacé. Cette annexe dit ce qui change de la version 0.15 (5 décembre 2026) aux versions 0.16, 0.17 et 0.18 (6 décembre 2026), et pourquoi. Les versions 0.2 à 0.15 restent au dossier, avec leur propre annexe datée.

**1. Une seule thèse.** La version 0.15 portait trois conclusions à la fois : l'égalité du rang et de l'ordre annoncée en première page, la question dite non avenue en section 7.4, et un NON en section 7 bis. La version 0.16 n'en porte qu'une, celle de l'auteur : la question est démontée par son cadre, ni prouvée ni réfutée, et la charge est renvoyée. La charpente est celle du mémoire Yang-Mills v1.0.

**2. L'annonce d'égalité retirée.** La phrase « le rang et l'ordre sont égaux, parce qu'ils comptent les mêmes doublements » n'était portée par aucun énoncé compilé : les étapes 8, 14 et 16 la prenaient en hypothèse (`OnePerTurn`, `Statement`, `hprop`), et l'essai `BirchEssai` restait rouge. Elle est retirée de la chaîne. Responsabilité : le scribe.

**3. Les étapes sorties de la chaîne.** Les étapes 6, 8, 12, 14, 15 et 16, ainsi que l'essai `BirchEssai`, posent ou emploient la conjecture d'origine de 1965 sous forme de définition ou d'hypothèse. Elles compilent, et elles restent au dépôt, données en annexe B telles quelles. Elles ne font plus partie de la démonstration. Les étapes 2 et 4 (l'octogone, les rangs records lus sur les faces 4 et 5, et l'assemblage des étapes 1 à 3) sont conservées en annexe B comme rapprochements de l'auteur.

**4. L'étape 17 (d), corrigée par l'étape 18.** L'énoncé `one_side_does_not_give_the_pair` valait pour tout nombre N et ne disait donc rien ; la phrase posée dessus (« d'un seul compte, l'écart n'est pas fixé ») était contredite par l'étape 17 (a) elle-même, puisque N′ = 2 (p + 1) − N. L'étape 18 énonce ce que les comptes disent : un côté donne l'autre. La chiralité de l'auteur est rendue à son étage, celui du rang (section 6). Responsabilité : le scribe.

**5. Le modulo retiré de l'adresse.** Dans les étapes 2 et dans les fichiers `Base19`, `BijectiveBase` et `FigureMeasures`, l'adresse était calculée par l'opérateur de leur modulo, puis réparée (« si n % 9 = 0 alors 9 »). Depuis le 6 décembre 2026, l'adresse est définie par le seul retranchement répété (`Adresse.lean`), et le modulo n'apparaît plus qu'à un endroit, sous leur nom, comme l'objet critiqué (`LeurModulo.lean`). Décision de l'auteur, 6 décembre 2026 : « Pas de modulo. »

**6. Les écritures qui gardent leur notation.** Les étapes 5, 7 (b), 10 et 14 emploient encore le type `ZMod` de Mathlib. Aux étapes 5 et 10, c'est voulu : on y montre leur geste. L'étape 7 (b), `nine_is_the_first_case`, écrite sur leurs étiquettes, est déjà corrigée par l'étape 10 (5 décembre 2026). L'étape 14 est hors de la chaîne. Les 26 fichiers du dossier `riemann/` qui emploient l'opérateur ne sont pas encore repris.

**7. Les statuts.** L'échelle Th, F, C, L est remplacée par les statuts symétriques décidés par l'auteur le 4 décembre 2026 : lu sous les axiomes de Lean, lu sous les axiomes du corpus ; avec F pour les faits reçus et A pour les axiomes de l'auteur.

**8. Les tableaux de comptes retirés.** Les tableaux de l'ancienne annexe C (proportions sur trois courbes, « poussée », « reçu du modulo ») ne sont pas repris : la démonstration est de structure, et des proportions comptées n'y ajoutent rien. Ils restent dans la version 0.15.

**9. Les corrections sorties du corps.** Les corrections datées qui figuraient dans le corps de la version 0.15 (pas 4, section 5, section 7 bis.1) sont ici, en annexe, selon la règle de l'auteur du 3 décembre 2026.

**10. Ce qui est repris de la version 0.15 sans changement de fond.** La section 0 (l'axiome, ce qu'une preuve certifie, le précédent, non avenue), les étapes 1, 3, 5, 7, 9, 10, 11, 13 et 17 (a) à (c), l'argument des deux branches sur Goldfeld, le rapprochement du √2 avec la figure.

**11. Version 0.17 (6 décembre 2026, matin).** Deux changements. La phrase de la section 5.2, « le rang compte des tours », était lâche : le rang compte les cercles indépendants qui ne ferment pas (section 3, étape 9), et les multiples d'un même point sont un seul cercle. Elle est corrigée, ainsi que deux phrases qui en dépendaient (sections 0.5 et 9.4). Responsabilité : le scribe. Et l'étape 20 est ajoutée à la chaîne : le double du point (294, 5040), calculé en fractions exactes. Une relecture extérieure du 6 décembre donnait pour ce double une abscisse inexacte ; le compte a été refait, et seul le compte refait est gardé.

**12. Version 0.18 (6 décembre 2026).** Après une lecture critique extérieure, dont seuls les comptes refaits sont gardés. Cinq corrections, toutes de la responsabilité du scribe.

- *Le champ `on_their_own_curve` de l'étape 19.* Il valait pour tout corps ; sur un corps sans fin, Lean donne 0 au compte, et l'énoncé ne disait rien. Il demande maintenant un compte fini.
- *La section 10 et la section 9.5.* La version 0.16 écrivait que « l'ensemble de ces lectures suffise à rendre le rang » était leur conjecture. C'est un théorème, de Faltings (1983). La phrase est retirée ; la charge est reportée sur la lecture au centre.
- *La section 7.* « Ce n'est pas une ressemblance : c'est la même ligne » est retiré : la formule y ↦ −1 − y tient à l'écriture y² + y de la courbe.
- *Les sections 1.4 et 5.1.* « Le centre vide est devenu un centre occupé » comparait deux miroirs différents. Les deux lignes sont gardées, chacune pour ce qu'elle dit ; et il est dit que l'étiquette 0, seule, ne retire rien : ce sont les tours jetés qui font la perte.
- *La section 9.6.* L'état de Mathlib est précisé : la série L existe en amont, le prolongement non.

Ajouts : l'étape 21 (le point qui tourne est deux fois le triangle 3-4-5, plus un point qui ferme ; critère de la hauteur ; confusion en 5 et en 7, levée en 11) ; quatre champs à l'étape 19, qui en compte vingt-quatre ; les faits déjà sus de Lutz et Nagell, Faltings, Dokchitser, Bhargava, Skinner et Zhang, et le groupe de Tate et Shafarevich, cités à leur place. Un compte de la lecture extérieure n'a pas tenu : elle donnait la confusion pour propre au premier 5 ; elle se reproduit en 7.
