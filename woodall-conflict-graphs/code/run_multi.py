from exhaustive import exhaustive_multi
print("n=5 M=4 sample=8:", exhaustive_multi(5, 4, sample=8, seed=7), flush=True)
print("n=6 M=3 sample=6:", exhaustive_multi(6, 3, sample=6, seed=11), flush=True)
print("n=7 M=2 sample=3:", exhaustive_multi(7, 2, sample=3, seed=13), flush=True)
