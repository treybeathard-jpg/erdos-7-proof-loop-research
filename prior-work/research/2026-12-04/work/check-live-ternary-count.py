from itertools import product

def check(h, rows):
    modulus = 3**h
    pure = [(m, a) for m, a in rows if m in {3**i for i in range(1, h+1)}]
    for m, a in pure:
        assert sum((t-a) % m == 0 for t in range(modulus)) == modulus//m
    live = sum(all((t-a) % m != 0 for m, a in pure) for t in range(modulus))
    assert live >= (modulus + 1)//2
    return live

cases = 0
for h in range(4):
    choices = [[None, *range(-3**i, 0)] for i in range(1, h+1)]
    for phases in product(*choices):
        rows = [(3**i, a) for i, a in enumerate(phases, 1) if a is not None]
        check(h, rows)
        cases += 1
assert cases == 1165
for h in range(9):
    rows = [(3**i, 3**(i-1)-1-3**i) for i in range(1, h+1)]
    assert check(h, rows) == (3**h+1)//2
assert check(0, []) == check(0, [(5, -9), (7, 2)]) == 1
assert check(2, [(9, -8), (15, -4), (25, 3)]) == 8
assert check(3, [(3, 0), (9, 0), (27, 0)]) == 18
assert sum(all((t-a) % 3 != 0 for a in (0,1)) for t in range(3)) == 1
assert sum(t % 1 != 0 for t in range(1)) == 0
print(f'{cases} exhaustive signed phase/absence patterns at heights 0 through 3')
print('sharp cases at heights 0 through 8; empty, exterior-only, depth gaps, nested exclusions')
print('dropping distinctness or allowing modulus 1 violates the proposed lower count')

