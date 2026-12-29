# The minimum width of a thin leaper board

**Written result with exact Python checks; not Lean-formalized.** Fix an integer `k ≥ 2`. On an ordinary rectangular board of height `2k+1`, the least width allowing a closed Hamiltonian tour by a (1, 2k)-leaper is **12k**. The piece moves one cell along one coordinate and exactly 2k along the other, in either direction. For example, for a (1, 8)-leaper on a board nine rows high, width 48 is attainable and no smaller width works.

[Knuth's question (1994), p. 20](https://arxiv.org/pdf/math/9411240#page=20) concerns a **closed** tour that visits every cell, not an open path, a disjoint cycle cover, or every sufficiently wide board. Knuth already recorded the answer 24 for k=2 and the lower bound 36 for k=3. The ordinary knight (k=1) has minimum width 10 on the three-row board and is excluded.

The [proof](paper.tex) uses a five-column obstruction below the proposed width and constructs a spanning circuit at the threshold. Four small tiles form one cycle. Inserting two copies of the middle tile does not change the way its six paths connect, and stretching a row then gives the required height.

Run `python3 -I -B verify.py` to replay the finite tile, obstruction and sample-board checks with Python's standard library. The two expansion arguments, not a search over bounded sizes, cover every k. See the [verification record](AUDIT.md).
