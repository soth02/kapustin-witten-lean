# What happens when two strands bend?

Imagine drawing two long, straight stripes on a floor. Mark the middle of each stripe, then redraw a short section so that it bows to one side. Far from the marks, the old and new drawings line up. Can a pair of fields above the floor adjust to the new drawing and still obey the same equations everywhere?

That is the question behind this project. The answer, for the pair of strands built here, is **yes for every sufficiently small bend**. The proof also says how the size of the adjustment depends on the bend and when the answer is unique.

## What do the stripes stand for?

In the mathematics the “floor” is a three-dimensional boundary. There is one more coordinate, height, on its interior side. Each stripe is a curve where the boundary conditions change. A field assigns mathematical information to each interior point. Here there are two linked fields. One describes how to compare internal directions at nearby points. The equations constrain how it and its partner can vary together.

The drawing below projects the three boundary coordinates onto a page. The colored curves are two strands of infinite length, shown through a finite window. One bend can change independently of the other. Each frame shows a separate choice of boundary curves.

![Two parallel strands bend only in their middle sections. The ends stay straight as the bend sizes change.](figures/boundary-bends.gif)

[Still image](figures/boundary-bends.png) · [Video with pause and seek](figures/boundary-bends.mp4)

## Why does a correction have to exist?

Before bending anything, the proof needs a field it can start from. A single function gives a number at each point of a three-dimensional slice. If those numbers satisfy a particular equation, they determine a suitable pair of fields for the straight geometry. The numbers must also behave correctly near the floor.

Here is one way to see the difficulty. There is a simple formula, built from the height and the distances to the two strands, that has just the right overall size. Plug it into the equation at one test point and the two sides miss by **exactly 1/65**. Even perfect agreement with a size estimate cannot repair that mismatch. The proof instead constructs a function that passes the equation at every interior point. [Exact calculation](../lean/Core212.lean) · [Construction](../lean/KWExistentialReference.lean)

Now bend the strands. Moving the straight solution along with them gives a starting guess. The guess generally leaves an error. The proof shows that the error can be corrected and that the corrected fields have the required behavior near the floor, next to each strand, and far away.

Two obstacles help explain the work. A large change to a field might barely register in the equations. The first estimate rules that out for the linearized problem. Or there might be a kind of error that every available adjustment misses. The second argument rules out such a direction. A third argument checks what the repaired fields do as they approach ordinary parts of the floor. An error estimate averaged over the interior would say too little about what happens there.

## How much can change?

Add the absolute sizes of the two bends. Bending one strand left and the other right still uses up bend allowance on both. For all sufficiently small totals, the size of the correction is bounded by a fixed constant times that total. Here “size” measures the correction and how it varies in all four directions throughout the interior. The theorem also controls a version that gives extra weight to behavior near the floor.

![A vertical bar sweeps under a sloping ceiling. Smaller total bends permit smaller corrections, and the ceiling stays below a fixed radius.](figures/correction-budget.gif)

[Still image](figures/correction-budget.png) · [Video with pause and seek](figures/correction-budget.mp4)

The moving bar shows the range allowed by an inequality. Its tip marks an upper bound. The proof supplies no numerical maximum bend or measured correction to plot. The horizontal line has a different job. It fixes which other answers can be compared. Once two candidates are expressed using the same convention for their internal directions (the **gauge**), any two smooth exact answers in that energy ball agree throughout the interior.

## What did Lean check?

The formal statement ties three facts to **one choice of starting data**. The geometry is valid, its scalar function works, and its small bends have the correction and uniqueness properties above. This matters because solving the scalar equation for one geometry would tell us little about bending a different one.

Two Lean proofs reach that statement. The local verification rechecks both endpoints against a frozen library of dependencies. The project also provides a smaller geometry example that builds from source. A fully fresh build of every research module is still open. The result concerns these two strands and their allowed bends. Extending it to another knot or link is a further mathematical problem. [Formal statement](../lean/KWExistentialMinimum.lean) · [Mathematical paper](../paper/kw-two-strands.pdf) · [Verification record](../proof/verification.md)
