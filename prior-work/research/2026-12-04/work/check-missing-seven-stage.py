from fractions import Fraction as F


def positive(value):
    return max(F(0), value)


cap = F(3, 2)
for depth in range(9):
    pure_mass = sum((F(1, 7**e) for e in range(2, depth + 1)), F(0))
    expected = F(0) if depth < 2 else F(1, 42) - F(1, 6 * 7**depth)
    assert pure_mass == expected
    assert pure_mass <= F(1, 42)

zero_weights = []
case_count = 0
for s in range(5):
    padded_mass = F(s, 7)
    surviving_bound = min(F(1), cap * (1 - padded_mass))
    zero_weights.append(surviving_bound - cap / 7)

    assert surviving_bound >= cap / 7
    for depth in range(1, 9):
        tail = cap / 7**depth
        next_tail = cap / 7**(depth + 1)
        assert min(surviving_bound, tail) == tail
        assert tail - next_tail == F(9, 7**(depth + 1))

    cutoff = F(13 - 6 * s, 7)
    for residual in (F(0), max(F(0), cutoff - F(1, 49)), max(F(0), cutoff), max(F(0), cutoff + F(1, 49))):
        from_union_bound = positive(1 - cap * (1 - F(1, 42) - padded_mass - residual / 6))
        closed_form = positive(residual + 6 * padded_mass - F(13, 7)) / 4
        assert from_union_bound == closed_form

    # Unit cells have mass 1/49. Include all cardinalities allowed
    # by the upper capacities, even if a particular geometry is impossible.
    for pure_cells in range(2):
        for mixed_cells in range(50):
            residual = F(6 * mixed_cells, 49)
            for deleted_cells in range(max(pure_cells, 7 * s, mixed_cells), min(49, pure_cells + 7 * s + mixed_cells) + 1):
                good = F(49 - deleted_cells, 49)
                loss = positive(1 - cap * good)
                assert loss <= positive(residual + 6 * padded_mass - F(13, 7)) / 4
                if loss:
                    fillable = 1 - F(pure_cells, 49) - good
                    assert fillable > 0
                    assert F(0) < loss / fillable <= cap
                assert 1 - loss <= surviving_bound
                case_count += 1

assert zero_weights == [F(n, 14) for n in (11, 11, 11, 9, 6)]
print(f"depth-2 cardinality cases={case_count}")
print("zero weights=" + ",".join(str(x) for x in zero_weights))
