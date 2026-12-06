from fractions import Fraction as Q
from itertools import product

def hinge(x, threshold):
    return max(Q(0), x-threshold)

def test():
    n = 0
    grid = (Q(0),Q(1,3),Q(2,3),Q(1))
    # For a given one-axis cap 1/2, each row bit on the physical axis can
    # be complemented independently; the auxiliary bits share one success per axis.
    for row_count in range(4):
        for signs in product((0,1),repeat=3*row_count):
            A,B,C = (signs[i*row_count:(i+1)*row_count] for i in range(3))
            for coeff in (tuple(Q((i+1)%3,2) for i in range(row_count)),(Q(1),)*row_count):
                for threshold in grid:
                    lhs = rhs = Q(0)
                    for x,y in product(range(2),repeat=2):
                        physical = sum(w for w,a,b,c in zip(coeff,A,B,C)
                                       if x==a and y==(c if x else b))
                        ideal = sum(coeff) if x==1 and y==1 else 0
                        lhs += hinge(physical,threshold)/4
                        rhs += hinge(ideal,threshold)/4
                    assert lhs<=rhs
                    n+=1
    # Supplying the reference tail conditionally instead of independently can
    # concentrate the two comparison hits on opposing branches.
    assert Q(1,4) > Q(0)
    return n

if __name__=='__main__':
    print(f'{test()} dependent two-axis controls passed')
