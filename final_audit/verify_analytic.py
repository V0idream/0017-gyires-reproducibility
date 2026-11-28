"""Rational endpoint and invariant-coefficient checks derived for the final audit."""
from fractions import Fraction as Q
from math import comb, factorial, prod


def exp_bounds(x, degree=28):
    lower = sum(x**j / factorial(j) for j in range(degree + 1))
    first = x**(degree + 1) / factorial(degree + 1)
    return lower, lower + first / (1 - x / (degree + 2))


def weights(n, m):
    return prod(Q(n, n - j) for j in range(m))


def derangements(n):
    return sum((-1)**j * (factorial(n) // factorial(j)) for j in range(n + 1))


def series(b, start):
    return b**start / (1 - b)


def positive_term(n):
    return Q(n, n - 1) - Q(4*n, 3*(n - 1)*(n - 2))


def gram(n, r):
    return Q(n, 2*(n - 1))*r*r + series(Q(74, 5)*r*r, 3)/(r*r)


def near(n, r, cutoff, ratio):
    assert Q(n, n - cutoff)*cutoff*r*Q(265, 264)**2 < ratio
    return Q(135, 8)*Q(n, n - cutoff)**5*r**3/(1 - ratio)


def report(name, value, threshold):
    assert value > threshold
    print(f"{name}: {float(value):.10f} > {threshold}")


def universal():
    for x, top in [(Q(2), Q(37, 5)), (Q(5, 4), Q(3491, 1000)),
                   (Q(3, 2), Q(4482, 1000)), (Q(3, 4), Q(1059, 500)),
                   (Q(1, 15), Q(11, 10)), (Q(1), Q(3))]:
        assert exp_bounds(x)[1] < top
    assert exp_bounds(Q(1))[0] > Q(27, 10)
    assert Q(817, 1000)**2 > Q(2, 3)
    r = Q(1, 24)
    small_tail = sum(weights(m, m)*Q(derangements(m)**2, factorial(m))*r**(m-2)
                     for m in range(5, 11))
    assert Q(20, 3)**2 > Q(484, 11)
    assert (Q(3491, 1000)*r)**2*Q(12, 11)*Q(23, 3) < Q(43, 100)**2
    small = positive_term(5) - weights(5, 4)*r*r - gram(5, r)
    small -= 2*(small_tail + series(Q(43, 100), 11)/r**2)
    report("All orders 5..242, radius 1/24", small, Q(1, 4))
    n, r = 243, Q(1, 27)
    assert (Q(3491, 1000)/9)**2*Q(11, 10)*(Q(1, 9)+Q(817, 1000)) < Q(41, 100)**2
    assert Q(100, 41)**9 > Q(37, 5)
    fifth = positive_term(n) - weights(n, 4)*r*r - gram(n, r)
    fifth -= 2*(near(n, r, 10, Q(2, 5)) + series(Q(41, 100), 10)/r**2)
    report("Orders n >= 243, radius 1/(9 n^(1/5))", fifth, Q(13, 20))
    assert 10**14 * 9**35 < 24**35
    assert 48*Q(4482, 1000)**2 < 32**2
    assert (2*Q(3491, 1000))**4 * 2 * Q(19, 18)**2 < 9**4
    assert Q(3, 8)**4 < Q(5, 1)**3 * Q(1, 8)**4
    assert 4*52**2 < Q(6, 5)**51 and Q(53, 52)**2 < Q(6, 5)
    assert 15**2 < 51*Q(27, 10)**2
    assert Q(1059, 500)*Q(2, 15)*Q(11, 10)*Q(6, 5) < Q(2, 5)
    assert 1620**2 < 10**7
    n, r = 10**7, Q(1, 240)
    assert Q(37, 5)*Q(11, 10)*r < Q(1, 20)
    assert Q(5, 2)**25 > 3 and Q(20)**(n//162) > 3
    seventh = positive_term(n) - weights(n, 4)*r*r - gram(n, r)
    seventh -= 2*(near(n, r, 51, Q(1, 4))
                  + series(Q(2, 5), 51)/r**2
                  + series(Q(1, 20), 100)/r**2)
    report("Orders n >= 10^7, radius 1/(24 n^(1/7))", seventh, Q(999, 1000))
    r = Q(1, 1000)
    assert 60*3*r < Q(1, 5)
    short_tail = factorial(5)*(3*r)**5 / (r*r*(1-Q(1, 5)))
    long_tail = 2*series(600*r, 61)/r**2
    uniform = positive_term(5)-weights(5, 4)*r*r-gram(5, r)
    uniform -= 2*(short_tail+long_tail)
    report("All orders n >= 5, radius 1/1000 using the public coefficient bound",
           uniform, Q(2, 3))


def linear_combination(*terms):
    return tuple(sum(c*v[i] for c, v in terms) for i in range(len(terms[0][1])))


def convolution(a, b):
    out = [Q(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def sos():
    # Basis: squared Frobenius norm squared, row squares, column squares,
    # squared Gram Frobenius norm, entry fourth powers.
    f, row, col, gram_sq, entry = [tuple(Q(i == j) for i in range(5)) for j in range(5)]
    p00 = linear_combination((Q(1, 16), f))
    p10 = linear_combination((Q(5, 12), row), (Q(-1, 12), f))
    p01 = linear_combination((Q(5, 12), col), (Q(-1, 12), f))
    p20 = linear_combination((Q(1, 4), gram_sq), (-1, p00), (-1, p10))
    p02 = linear_combination((Q(1, 4), gram_sq), (-1, p00), (-1, p01))
    p11 = linear_combination((Q(25, 9), entry), (Q(-5, 9), row),
                             (Q(-5, 9), col), (Q(1, 9), f))
    p12 = linear_combination((Q(5, 3), row), (Q(-1, 3), gram_sq), (-1, p10), (-1, p11))
    p21 = linear_combination((Q(5, 3), col), (Q(-1, 3), gram_sq), (-1, p01), (-1, p11))
    paa = linear_combination((Q(1, 2), f), (Q(-1, 2), gram_sq))
    p22 = linear_combination((1, f), *((-1, p) for p in
                             [p00, p10, p01, p20, p02, p11, p12, p21, paa]))
    e4 = (Q(1, 8), Q(-3, 4), Q(-3, 4), Q(1, 4), Q(3, 2))
    assert linear_combination((Q(27, 200), f), (-1, e4)) == linear_combination(
        (Q(27, 100), p10), (Q(27, 100), p01), (Q(27, 100), p12),
        (Q(27, 100), p21), (Q(7, 50), paa))
    print("All ten invariant projection coordinate rows:")
    for label, projection in zip(("00", "10", "01", "20", "02", "11", "12", "21", "aa", "22"),
                                 (p00, p10, p01, p20, p02, p11, p12, p21, paa, p22)):
        print(label, " ".join(str(x) for x in projection))
    t, h = Q(9, 20), Q(137, 125)
    a = (h**5-t**5-Q(5, 2)*t**3*(h*h-t*t))/(h*h-t*t)**2
    b = Q(5, 2)*t**3-2*a*t*t
    c = t**5-a*t**4-b*t*t
    u, v = h+2*t-a, c/(t*t*h)
    assert h*h >= Q(6, 5) and u > 0 and v > 0 and a > 0
    assert convolution(convolution([t*t, -2*t, 1], [h, -1]), [v, u, 1]) == [c, 0, b, 0, a, -1]
    k, s, R = Q(1461, 50000), Q(1789, 2000), Q(51, 100)
    assert k*k > Q(16, 625*30) and s*s > Q(4, 5)
    ryser = linear_combination((k*(a+3*b+10*c), f), (k*(s-3*a)/2, row),
                               (k*(s-3*a)/2, col), (2*a*k, gram_sq))
    quartic = linear_combination((Q(125, 12), e4), (Q(-5, 8), gram_sq))
    assert quartic == (Q(125, 96), Q(-125, 16), Q(-125, 16), Q(95, 48), Q(125, 8))
    target = linear_combination((1, quartic), (-Q(625, 12)*R, ryser))
    c2 = -Q(4, 5)*(target[1]+target[4]/5)
    c1 = Q(9, 25)*target[4]-c2
    c3 = Q(4, 3)*c2-2*target[3]
    lam = target[0]-c1*p11[0]-c2*p22[0]-c3*paa[0]
    assert min(c1, c2, c3) > 0 and lam < 0
    assert target == linear_combination((lam, f), (c1, p11), (c2, p22), (c3, paa))
    print("Coupled SOS coefficients:", *(str(x) for x in (lam, c1, c2, c3)))
    margin = lambda r: Q(5, 6)+lam*r*r-Q(5, 6)*r**4-Q(45, 64)*r**6-r**8
    report("Order five SOS radius 51/100", margin(R), Q(7, 1000))
    assert margin(Q(52, 100)) < 0  # Same certificate, not an inequality counterexample.


def supplementary():
    # The fixed-rank proof uses the same low and high degree split, at w=k^(1/4).
    assert 7**4*135 < 24**4
    n, r = 135, Q(1, 24)
    ratio = Q(135, 110)*8*r*Q(265, 264)**2
    assert ratio < Q(1, 2)
    block = Q(135, 8)*Q(135, 110)**5*r**3/(1-ratio)
    b = Q(37, 105)
    assert (1/b)**7 > Q(37, 5)
    fixed = positive_term(n)-weights(n, 4)*r*r-gram(n, r)
    fixed -= 2*(block+series(b, 8)/r**2)
    report("Fixed rank, uniform margin at n >= 135", fixed, Q(1, 2))

    def proj_coefficient(n, m):
        return sum(Q((-1)**(m-k)*comb(n-k, m-k)*n**k, factorial(k))
                   for k in range(m+1))

    # Independent endpoint checks for the general small-order balls used for rank one.
    for n, r in [(6, Q(11, 50)), (7, Q(21, 100)), (8, Q(1, 5)), (9, Q(19, 100))]:
        coeff = {m: proj_coefficient(n, m) for m in range(3, n+1)}
        assert min(coeff.values()) >= 0
        t = sum(coeff[m]*r**(m-2) for m in range(5, n+1))
        g = sum(coeff[m]*r**(2*m-2) for m in range(3, n+1))
        report(f"Order {n}, all directions, radius {r}",
               positive_term(n)-weights(n, 4)*r*r-2*t-Q(n, 2*(n-1))*r*r-g, 0)

    eup = Q(27183, 10000)
    assert exp_bounds(Q(1))[1] < eup
    for n in range(10, 17):
        for r in ([Q(1, 5)] if n < 16 else [Q(19, 100), Q(1, 5)]):
            a = Q(n, 2*(n-1))
            mmax = n if n < 16 else 12
            coeff = {3: Q(2, 3), 4: Q(3, 8)*weights(n, 4)}
            coeff.update({m: weights(n, m)*factorial(m)*(eup/m)**m
                          for m in range(5, mmax+1)})
            t = sum(h*r**(m-2) for m, h in coeff.items())
            g = sum(h*r**(2*m-2) for m, h in coeff.items())
            positive = 2*a+(a*a-a)*r*r
            if n == 16:
                t += series(eup*r, 13)/r**2
                g += series(eup*r*r, 13)/r**2
                positive = 1-r*r/4
            report(f"Rank one, {'n >= 16' if n == 16 else f'n = {n}'}, radius {r}",
                   positive-2*(1+a*r*r)*t-g, 0)

    # Operator and Frobenius conditions, with n=5 and sigma=23/100 in all
    # monotone error bounds.
    t, n = Q(23, 100), 5
    assert n*t*t > Q(1, 4)
    h = lambda x: Q(1, 2)+2*x/3+x*x/(1-x)
    eta = Q(9, 16)
    first = eta*h(t)**2*exp_bounds(h(t)/4)[1]/2+eta/(n*(1-t))
    other = eta*t*t*(Q(2, 3)+t*t/(1-t*t))/n
    other += eta*t**4*h(t*t)**2*exp_bounds(t*t*h(t*t)/4)[1]/2
    other += Q(n, 2*(n-1))*t*t
    report("High stable rank, universal spectral criterion",
           positive_term(n)-2*first-other, Q(1, 100))


if __name__ == "__main__":
    universal()
    sos()
    supplementary()
