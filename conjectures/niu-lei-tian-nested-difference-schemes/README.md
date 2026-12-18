# Literal nesting of strength-three difference schemes

**Proved. Written proof with exact Python checks.** This answers
[Xiaodong Niu, Jianguo Lei and Zihong Tian, *New results on nested
orthogonal arrays*, §2.1, Conjecture 2.9](https://arxiv.org/html/2612.25934v1#S2.SS1).

For each integer $r\ge2$, put $s=2r+1$. A cyclic-alphabet difference
scheme $\mathrm{D}_3(s^2,4,s)$ contains $r^2$ actual rows forming a
$\mathrm{D}_3(r^2,4,r)$. The marked rows use precisely the same integer
labels from $0$ through $r-1$ in both schemes. The nesting is a statement
about the rows before development, with no relabelling.

The [proof](paper.tex) starts with the affine scheme from the source.
For the marked rows it chooses short integer lifts, then translates
each by subtracting its minimum. This puts every entry in the common
alphabet without changing any of the four difference-pair tests.
The same argument works separately for all pairs $s\ge r\ge2$; when
$s=r$ the marked array is the whole array. There is no claim about a
simultaneously nested tower, subgroup embedding, or nested orthogonal
arrays after development.

Run the standalone [checker](verify.py) with ordinary Python 3:

```sh
python3 -B verify.py
```

The script checks 545 order pairs, testing all four triples of columns
of both schemes and literal row containment. The written proof handles
the unbounded range. See the [scope, credits and audit](AUDIT.md). No
Lean verification is claimed.
