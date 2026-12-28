# Note 218 · Can a frozen face lose essential equations?

**Yes, even for a minimum cover.** Two distinct rows can become the same nonconstant equation. A minimal subcover of a single face can also omit arbitrarily many variables. The [proof of Theorem 1.1][main] survives. Its [growth step][step] needs a cover on that face and can choose a fresh face after enlarging the row set.

## An exact test for the loss

In an [essential cover][def], fix any proper subset $D$ of the equations. Freeze the coordinates used by $D$ at any values that miss all its equations. Write $r$ for the number of remaining rows and $t$ for the number of remaining coordinates. Count rows by their original labels.

**If $2r-t\le3$, every remaining row is indispensable on every missed face. Loss is possible at four.** More generally, choose an inclusion-minimal subcover on each missed face. Start with no labels and add these subcovers in any order, skipping those that add no new label. Every remaining label is recovered, and the number $q$ of additions satisfies

$$
t\le 2r-2q.
$$

To see this, first take any irredundant cover, allowing constant equations. Mark any proper subset of its labels. Freeze their variables at a vertex they miss. By [Note 214's counting criterion on binary lists][criterion], some nonempty group of $h$ remaining equations uses at most $2h-2$ new coordinates. [Freezing][freeze] removes exactly the fixed coordinates. If some rows coincide, lift one representative per distinct equation. Append the group and repeat with fresh values. Thus **any** nonempty remainder of $a$ labels adds at most $2a-2$ coordinates beyond the marked labels. This argument uses the local lemma alone.

Apply that fact inside each selected face subcover, marking labels already collected. Previous subcovers may use still more coordinates, which only reduces the increment. Each remaining row has a vertex satisfying that row alone in the original cover. Its face misses $D$ and forces that row into every subcover there. The collected labels therefore use all $t$ remaining coordinates, because outside the frozen set the support of a row is the same on every face. Summing gives the inequality. Starting with a face that loses a row requires at least two additions.

## What is possible at a step of the proof?

The distinction between an arbitrary subset and a **crowded** subset matters. The staircase argument marks a crowded set $D$, so its fixed coordinates number at most $2|D|-2$. Adding the free coordinates gives $n\le 2m-2-2q$, where $m$ is the total number of rows. Thus a proper crowded set requires $2m-n\ge4$, and loss of a row on its face requires $2m-n\ge6$. A minimum essential cover has $2m-n$ equal to two or three. It has **no proper crowded subset**. In that case the initial local lemma already takes the whole cover.

The minimum examples below use an arbitrary starting set. The variant with a crowded starting set has additional rows. It attains $2m-n=2+2q$, including the first possible loss at six.

## Examples attaining the bound

Use $k\ge2$ pairs of bits $(a_i,b_i)$. Let $D$ consist of the one equation $\sum_i(a_i+b_i)=k$. Give each $i$ a separate group of $d_i\ge1$ further pairs $(u,v)$. In that group take one equation $u=v$ per pair and the equation

$$
a_i-b_i+\sum_{(u,v)\text{ in group }i}(u+v-1)=0.
$$

If $D$ misses, some $a_i=b_i$. That group covers because failure of all its pair equations makes the sum zero. Taking all first and further pairs unequal gives a private vertex for the equation in $D$. Changing just first pair $i$ to $(0,0)$ gives a private vertex for its sum equation. Changing one further pair in that group to $(0,0)$ gives a private vertex for its pair equation. All variables occur. There are exactly $n/2+1$ rows in even dimension $n$.

On each missed face the groups use disjoint variables. If no group in a proposed subcover covers, combine their avoiding assignments. Hence a minimal subcover consists of one whole group with $a_i=b_i$. Each group is forced somewhere, so $q=k=(2r-t)/2$. Taking $k=2$ and sizes $1,d$ shows how a single subcover can omit $2d$ variables. Once that group is appended, no point on the old face avoids the enlarged set.

This phenomenon also occurs with a **crowded** starting set as in the [paper][grow]. Add $2k$ new bits $z_j$, put all $z_j=1$ equations into $D$, and add $2\sum_j z_j$ to each group sum equation. Now $D$ uses $4k=2|D|-2$ variables. Its missed faces are exactly the old ones with all new bits zero. Old private vertices extend by zeros. Each new row is private with its bit alone set, all first pairs zero and all further pairs unequal.

For **coinciding rows**, take $k=2$ and use a single shared group of $d$ further pairs, counting its pair equations once and keeping both sum equations. The same private witnesses work, choosing every other first pair as $(0,1)$ to avoid cancellation. The size is again $n/2+1$. Freezing the four first bits to zero identifies the two sum equations, with $r=d+2$ and $t=2d$. The [Lean lift][lift] only uses that taking the image cannot increase cardinality.

## Checks and limits

[The test](growth.py) enumerates all equations with nonzero ternary normals up to sign and attainable right sides for $(n,m)=(2,2),(3,3),(3,4),(4,3)$. It checks every proper label subset and every missed face of the 4,247 essential families. Among [150,171 faces](growth.log) counted with their families and subsets, 115,340 admit a dispensable label. It checks the longest sequence of growing unions, including alternatives on a single face, and the constructions through dimension 16. The general bound is a written proof conditional on the local lemma. This check does not rebuild Lean.

~~~sh
python3 -I -B growth.py | diff -u growth.log -
~~~

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Main.lean#L19-L26
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/LowerBound.lean#L19-L35
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Definitions.lean#L24-L45
[criterion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/CrowdedSet.lean#L18-L39
[freeze]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Freezing.lean#L16-L45
[grow]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/grow.tex#L36-L46
[lift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Freezing.lean#L53-L60
