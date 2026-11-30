# shared table builder (exploratory)
P = "/Users/juliansambrano/GitHub/Primebeat_081426/units/0658-counterweight-four-zeros/run/pi_2pow.txt"
def build():
    pi = [int(x) for x in open(P).read().split()]
    assert len(pi) == 93
    N = [0] + [pi[m] - pi[m-1] for m in range(1, 93)]
    T = {}
    for r in range(93):
        T[(r, 0)] = N[r]
    for d in range(0, 92):
        for r in range(d+1, 93):
            T[(r, d+1)] = T[(r, d)] - T[(r-1, d)]
    P_ = {k: v for k, v in T.items() if 1 <= k[1] < k[0] <= 92}
    C = {k: 2**(k[0]-1-k[1]) - v for k, v in P_.items()}
    return P_, C
