# Preuve de la valeur 57

La question et la projection du réseau proviennent de [Kumthekar, Gasarch, Regli et Whitehouse, §4](https://arxiv.org/pdf/2611.14913). La valeur 57, l'obstruction périodique et l'argument de propagation sont dus à [O’Neill, Kirkby et Astra, §§3–5](https://charlesponeill.com/maths-releases/quadratic-differences/). Cette formalisation traite le coefficient commun demandé. Elle utilise de nouveaux arbres de décision et une séparation en deux régimes à $E=2F$. Elle ne revendique ni la priorité de la valeur ni la formalisation du coefficient asymétrique 39.

## Borne inférieure

Pour $e=1,f=0$, prendre le mot suivant, indexé de 0 à 56.

    302103023010230101321013212102121023230232301323013032130

À distance $d^2$, pour $1\le d\le 7$, les deux lettres diffèrent toujours. Les carrés supérieurs ne tiennent pas dans l'intervalle. La restriction du mot exclut tout $N\le57$, y compris 0. Le témoin existentiel de tout coefficient admissible impose donc $58\le N\le C+1$.

## Borne supérieure

Posons $E=|e|$, $F=|f|$ et $L=57(E+F)$. Changer $d$ en $-d$ ou permuter les extrémités permet les quatre choix de signes. Supposons qu'un coloriage de $[0,L]$ évite toute différence non nulle $Ed^2+Fd$. Prolongeons-le arbitrairement en une fonction $w$ sur les entiers. Seuls les labels dans l'intervalle seront utilisés. Aucun argument ne dépend d'une hypothèse de coprimalité.

Si $F=jE$ avec $1\le j\le8$, alors $E>0$. Les points $Ei$ pour $0\le i<115$ si $j=1$, ou $0\le i<110$ sinon, ont tous un label dans l'intervalle. Les huit arbres j1 à j8 réfutent leurs quatre-coloriages propres pour les distances non nulles $|d^2+jd|$. La vérification d'une arête dans Lean exhibe une entrée signée de valeur absolue au plus 24. La complétude de la liste des distances est inutile pour une réfutation.

Dans les autres cas, affectons à $(u,v)$ la couleur de $Fu+Ev$. Les pas $(d,\pm d^2)$ pour $1\le |d|\le8$ donnent des différences autorisées à orientation près. Aucune ne s'annule car $E+F>0$ et les huit rapports exceptionnels sont exclus.

* Si $E\le2F$, les points pairs ($u+v$ pair) de $[0,10]\times[0,64]$ ont des labels au plus $10F+64E\le L$. L'arbre far réfute les coloriages propres de ce graphe de 358 sommets. Ce cas inclut $E=0$.
* Si $E>2F$, utiliser les 406 points pairs de $[0,13]\times[0,57]$. Les labels sont au plus $13F+57E\le L$. L'arbre near impose le bloc décrit ci-dessous à tout coloriage propre. Ce cas inclut $F=0$.

## Bloc et propagation

Un bloc a pour base $(u,v)$ avec $0\le u\le9$, $2\le v\le19$ et $u+v$ pair. Soit $z=Fu+Ev$. Pour une parité $p\in\{0,1\}$, le certificat impose sur les 15 points $(u+2x,v+4y)$ avec $0\le x\le2$, $0\le y\le9$, $x+y\equiv p\bmod2$, la couleur $\pi(\phi(x,y))$ pour une permutation $\pi$, où
\[
\phi(x,y)=2(x\bmod2)+(\lfloor(y-x)/2\rfloor\bmod2).
\]
La couleur de ce point est celle de $\ell(x,y)=z+2Fx+4Ey$. Gardons les points de la même parité avec $x\ge0$ et $\ell\in I=[z-2E,z+38E+4F]\subset[0,L]$. Dans les trois premières colonnes, l'appartenance à $I$ impose $0\le y\le9$ car $E>2F$.

Pour $x\ge3$, chaque ligne du tableau fournit deux prédécesseurs de même phase, $(x-a,y-a^2)$ et $(x-b,y+b^2)$. Les trois phases sont distinctes et différentes de la phase courante.

| $a$ | $b$ | Écart des labels |
|---:|---:|---:|
| 1 | 3 | $40E-4F$ |
| 3 | 1 | $40E+4F$ |
| 2 | 2 | $32E$ |

Leurs labels encadrent strictement celui du point courant et leur écart ne dépasse pas la longueur de $I$. Au moins un prédécesseur appartient donc à la fenêtre. La différence correspond à l'entrée $2a$ ou $-2b$, à orientation près. Par récurrence forte sur $x$, trois couleurs sont exclues et la quatrième est celle prescrite.

Enfin, prendre une solution entière de $(4E+2F)a+8Eb=0$ avec $a>0$ minimal. Il en existe une avec $a=8E$. Les deux coordonnées ne peuvent être simultanément paires, sinon on divise par deux. Les points $(0,p)$ et $(a,p+a+2b)$ ont même parité et même label dans $I$, mais des phases différentes. L'injectivité de $\pi$ donne la contradiction cherchée.

## Certificats finis

Les fichiers binaires contiennent des entiers non signés de 16 bits en petit-boutiste, en parcours préfixe. Un indice de sommet impose l'examen de chaque couleur compatible, dans l'ordre croissant. Les couleurs encore absentes sont interchangeables. Un sommet sans choix clôt la branche. Un code au moins égal à 4096 désigne un bloc avec une permutation vérifiée sur les quinze points. Le vérificateur indépendant exige l'épuisement simultané de l'arbre et du fichier.

Lean encode chaque classe de couleur par un masque d'entier naturel. À la racine, splitNode justifie le renommage par une transposition. Après utilisation de trois couleurs, run explore chaque choix compatible, avec une profondeur bornée et un flux de chiffres de 14 bits terminé par 1. L'échec renvoie 0. Le lemme checkRun prouve que tout résultat non nul exclut le coloriage supposé. Les preuves de calcul sont des réflexivités vérifiées par conversion dans le noyau. Les tables d'adjacence sont certifiées séparément par ofAudit. Aucune hypothèse de correction du générateur ou du solveur Z3 n'entre dans le théorème.

