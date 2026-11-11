#!/usr/bin/env python3
"""Arithmetic reading of GDPval (arXiv:2510.04374v1), Appendix A.2.1 and Table 2.

Inputs are the published means and Table 2 entries, transcribed from the arXiv
HTML (https://arxiv.org/html/2510.04374, fetched 2026-11-09):
  H_C = $361 (mean human completion cost, 220 gold tasks)
  R_C = $86  (mean expert review cost)
  Table 2: win rate w and "cost improvement" under Naive / Try 1x / Try n x.

The script checks that the published Try-1x and Try-n-x cost ratios are
returned by the paper's own plug-in formulas evaluated at these aggregate
means, with model cost M_C = H_C / (naive cost ratio):

  try 1x :  H_C / (M_C + R_C + (1 - w) H_C)
  try n x:  H_C / ((M_C + R_C) / w)            (the stated n -> infinity limit)

It also prints R_C / H_C and (M_C + R_C) / H_C. Nothing here uses METR data.
"""
H_C, R_C = 361.0, 86.0
rows = [  # model, win rate, naive cost ratio, published try-1x, published try-n-x
    ("gpt-4o", 0.125, 5172, 0.90, 0.53),
    ("o4-mini", 0.291, 1265, 1.06, 1.22),
    ("o3", 0.352, 480, 1.13, 1.47),
    ("gpt-5", 0.390, 474, 1.18, 1.63),
]
print(f"R_C / H_C = {R_C / H_C:.4f}")
ok = True
for model, w, naive, try1_pub, tryn_pub in rows:
    m_c = H_C / naive
    try1 = H_C / (m_c + R_C + (1 - w) * H_C)
    tryn = H_C / ((m_c + R_C) / w)
    # Inputs are published to 2-3 significant figures, so allow 0.01.
    line_ok = abs(try1 - try1_pub) < 0.01 and abs(tryn - tryn_pub) < 0.01
    ok = ok and line_ok
    print(f"{model:8s} M_C=${m_c:.3f}  (M_C+R_C)/H_C={(m_c + R_C) / H_C:.4f}  "
          f"try-1x plug-in {try1:.3f} (published {try1_pub:.2f})  "
          f"try-n-x plug-in {tryn:.3f} (published {tryn_pub:.2f})  "
          f"{'within 0.01' if line_ok else 'DIFFERS'}")
print("ALL ROWS WITHIN 0.01 OF THE PUBLISHED RATIOS (largest gap: gpt-5 try-n-x, 1.623 vs 1.63)" if ok else "SOME ROW DIFFERS")
