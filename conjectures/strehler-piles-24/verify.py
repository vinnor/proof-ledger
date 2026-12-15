"""Exact replay of the 376-exchange certificate for twenty-four piles.

Run with Python 3.12 or newer. This standalone check needs no input,
third-party package, network access, or search.
"""

# In original labels, swap min(left) with max(right).
# A=boundary 1|2, B=2|3, ..., W=23|24. Read left-to-right, top-to-bottom.
WORD = "".join("""
WVUTSRQPONMLKJIHGFEDCBAWVUTSRQPONMLKJIHGFEDCBAVUTSRQPONMLKJI
HGFEDCBWVUTSRQPONMLKJIHGFEDCBUTSRQPONMLKJIHGFEDCWVUTSRQPONML
KJIHGFEDCTSRQPONMLKJIHGFEDVUTSRQPONMLKJIHGFEDSRQPONMLKJIHGFE
JKLMNOPQRSTUVWIJKLMNOPQRSTUVWKLMNOPQRSTUVHIJKLMNOPQRSTUVSRQP
ONMLKJIHGFENMLKJIHGFTSRQPONMLKJIHGFKJILKJMLKMLOPQPONMONRQPOS
TRQPSRQPUTSRQTSRUTSNLMJIHIJKLMNOPQRSQROPNOMNJKLGHIJKLMNOPQRH
IJKLMGHIJKLMNOPQ
""".split())


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def replay(word):
    """Direct simulation of unordered piles. No ranks, sorting theorem or search."""
    piles = [[i, i] for i in range(1, 25)]
    for step, letter in enumerate(word, 1):
        i = ord(letter) - ord("A")
        require(0 <= i < 23, f"out-of-range boundary at step {step}")
        left, right = piles[i], piles[i + 1]
        x, y = min(left), max(right)
        require(x != y, f"equal-value exchange at step {step}")
        left.remove(x)
        right.remove(y)
        left.append(y)
        right.append(x)
    require(piles == [[i, i] for i in range(24, 0, -1)], "goal not reached")


def rank_check(word):
    """Second simulation on 48 distinct ranks, checking every crossing."""
    ranks = list(range(48, 0, -1))
    for step, letter in enumerate(word, 1):
        i = "ABCDEFGHIJKLMNOPQRSTUVW".index(letter)
        j = 2 * i
        a, b, c, d = ranks[j:j+4]
        require(a > c and b > c and b > d, f"non-reduced step {step}")
        ranks[j:j+4] = c, a, d, b
        if step == 275:
            distance = sum(max(0, (x-1)//2 - k//2) for k, x in enumerate(ranks))
            require(distance == 101, "prefix distance changed")
    require(ranks == list(range(1, 49)), "rank mismatch")


def main():
    lower = (2 * 24 * 23 + 24 + 2) // 3
    require(len(WORD) == lower == 376, "wrong length")
    replay(WORD)
    rank_check(WORD)
    # Reverse the line and complement labels: another valid certificate.
    replay("".join(chr(ord('A') + ord('W') - ord(c)) for c in WORD))
    # Replay without a length check, so these controls test the dynamics.
    for bad in (WORD[:-1], WORD[:275] + WORD[276:],
                WORD[:200] + "A" + WORD[201:], "X" + WORD[1:]):
        try:
            replay(bad)
        except ValueError:
            continue
        raise ValueError("negative control unexpectedly accepted")
    print("PASS: 376 legal exchanges, reversed 24 piles, 1128 rank crossings.")
    print("PASS: mirrored positive control and four negative controls.")


if __name__ == "__main__":
    main()
