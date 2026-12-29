"""Compare unary tuple-size bounds without evaluating any word."""
count = 0
for n in range(33):
    for k in range(33):
        for ell in range(33):
            word_cap = ell*(2*n+2)+1
            pair_cap = word_cap*2 + 1
            tuple_cap = k*(pair_cap+1)+1
            bound = 4*(n+1)*(k*(ell+1)+1)
            assert 2*n+1+tuple_cap+1 <= bound
            if n*k*ell > 0:
                assert bound <= 24*n*k*ell
            if ell == 0:
                assert 2*n+1+tuple_cap+1 == 2*n+4*k+3
            count += 1
print(f"Checked {count} length triples. Empty words with n = 3 and k = 2 cost {2*3+4*2+3} bits.")
