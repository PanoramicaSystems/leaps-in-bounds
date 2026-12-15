module
public import LeapsInBounds.Proofs.GolombThirty.FastDual

@[expose] public section

namespace LeapsInBounds.Proofs.GolombThirty.FastDual

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def r0 : Cut := fromMask Box0.m0 [-6, -4, -2, 0, 1, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, -1, 0, 2, 4, 6]
  6328 (by decide +kernel) (by decide +kernel)

def r1 : Cut := fromMask Box0.m1 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 1, 1, 3, 5, 6]
  9453 (by decide +kernel) (by decide +kernel)

def r2 : Cut := fromMask Box0.m2 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 1, 3, 4, 6]
  9180 (by decide +kernel) (by decide +kernel)

def r3 : Cut := fromMask Box0.m3 [-5, -3, -1, 1, 2, 3, -1, -2, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -2, -1, 1, 3, 5]
  3741 (by decide +kernel) (by decide +kernel)

def r4 : Cut := fromMask Box0.m4 [-5, -3, -1, 1, 2, 2, -1, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -2, -1, 1, 3, 5]
  3828 (by decide +kernel) (by decide +kernel)

def r5 : Cut := fromMask Box0.m5 [-4, -2, 0, 2, 4, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 1, 3]
  703 (by decide +kernel) (by decide +kernel)

def r6 : Cut := fromMask Box0.m6 [-8, -6, -4, -3, -1, -1, 0, 1, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 0, 1, 2, 2, 4, 6, 8]
  13366 (by decide +kernel) (by decide +kernel)

def r7 : Cut := fromMask Box0.m7 [-9, -7, -6, -4, -2, -2, -1, 0, 1, 2, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 1, 2, 3, 4, 5, 7, 9]
  17766 (by decide +kernel) (by decide +kernel)

def r8 : Cut := fromMask Box0.m8 [-4, -2, 0, 1, 3, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -3, -2, 0, 2, 4]
  1770 (by decide +kernel) (by decide +kernel)

def r9 : Cut := fromMask Box0.m9 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 0, 0, 1, 3, 5, 6]
  9316 (by decide +kernel) (by decide +kernel)

def r10 : Cut := fromMask Box0.m10 [-8, -6, -4, -2, -1, -1, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 1, 2, 2, 4, 6, 7]
  13041 (by decide +kernel) (by decide +kernel)

def r11 : Cut := fromMask Box0.m11 [-5, -3, -1, 1, 2, 3, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -2, -1, 1, 3, 5]
  3655 (by decide +kernel) (by decide +kernel)

def r12 : Cut := fromMask Box0.m12 [-9, -7, -5, -4, -2, -2, -1, 0, 1, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 1, 2, 3, 4, 5, 7, 9]
  17578 (by decide +kernel) (by decide +kernel)

def r13 : Cut := fromMask Box0.m13 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, 0, 0, 1, 3, 5, 7]
  9453 (by decide +kernel) (by decide +kernel)

def r14 : Cut := fromMask Box0.m14 [-10, -8, -6, -4, -3, -3, -2, -1, 0, 1, 3, 0, -1, 0, 0, 0, 0, 1, 0, -3, -1, 0, 1, 2, 3, 3, 4, 6, 8, 10]
  20910 (by decide +kernel) (by decide +kernel)

def r15 : Cut := fromMask Box0.m15 [-3, -1, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 2]
  66 (by decide +kernel) (by decide +kernel)

def r16 : Cut := fromMask Box0.m16 [-5, -3, -1, 1, 1, 2, -2, -1, -1, 0, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 0, 1, 2, 1, -2, -2, 0, 1, 3, 5]
  4465 (by decide +kernel) (by decide +kernel)

def r17 : Cut := fromMask Box0.m17 [-10, -8, -6, -4, -4, -3, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, 1, 0, -2, -1, 0, 1, 2, 3, 3, 5, 6, 8, 10]
  21736 (by decide +kernel) (by decide +kernel)

def r18 : Cut := fromMask Box0.m18 [-7, -5, -4, -2, -2, -1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, 0, 1, 1, 2, 4, 6, 8]
  12880 (by decide +kernel) (by decide +kernel)

def r19 : Cut := fromMask Box0.m19 [-6, -4, -2, -1, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, -1, 0, -1, 1, 3, 4, 6]
  8646 (by decide +kernel) (by decide +kernel)

def r20 : Cut := fromMask Box0.m20 [-5, -3, -1, 1, 2, 3, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -3, -2, -1, 1, 3, 5]
  3570 (by decide +kernel) (by decide +kernel)

def r21 : Cut := fromMask Box0.m21 [-6, -4, -3, -1, 0, 0, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, 0, 0, 1, 3, 5, 7]
  9180 (by decide +kernel) (by decide +kernel)

def r22 : Cut := fromMask Box0.m22 [-5, -3, -1, 1, 2, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 1, -2, -2, -1, 1, 3, 5]
  3828 (by decide +kernel) (by decide +kernel)

def r23 : Cut := fromMask Box0.m23 [-8, -6, -4, -2, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, 0, 1, 1, 2, 4, 6, 8]
  13203 (by decide +kernel) (by decide +kernel)

def r24 : Cut := fromMask Box0.m24 [-9, -7, -5, -3, -3, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, -2, -1, 0, 1, 2, 2, 4, 5, 7, 9]
  17391 (by decide +kernel) (by decide +kernel)

def r25 : Cut := fromMask Box0.m25 [-6, -4, -2, 0, 0, 1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 2, -1, -1, -1, 0, 2, 4, 6]
  6670 (by decide +kernel) (by decide +kernel)

def r26 : Cut := fromMask Box0.m26 [-10, -8, -6, -4, -4, -3, -2, -1, 0, 1, 3, -1, 0, 0, 0, 0, 0, 1, -1, -2, -1, 0, 1, 2, 3, 3, 5, 6, 8, 10]
  21528 (by decide +kernel) (by decide +kernel)

def r27 : Cut := fromMask Box0.m27 [-8, -6, -4, -2, -1, -1, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 1, 2, 2, 4, 5, 7]
  12880 (by decide +kernel) (by decide +kernel)

def r28 : Cut := fromMask Box0.m28 [-8, -6, -4, -2, -1, -1, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0, 1, 1, 2, 4, 5, 7]
  12720 (by decide +kernel) (by decide +kernel)

def r29 : Cut := fromMask Box0.m29 [-5, -3, -1, 1, 2, 3, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -2, -1, 1, 3, 4]
  3570 (by decide +kernel) (by decide +kernel)

def r30 : Cut := fromMask Box0.m30 [-9, -7, -5, -3, -2, -1, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  16471 (by decide +kernel) (by decide +kernel)

def r31 : Cut := fromMask Box0.m31 [-5, -3, -1, 1, 3, 4, -1, -2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 1, 1, -3, -2, 0, 2, 4]
  2145 (by decide +kernel) (by decide +kernel)

def r32 : Cut := fromMask Box0.m32 [-9, -7, -5, -4, -3, -2, -1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 1, 2, 3, 4, 5, 7, 9]
  17766 (by decide +kernel) (by decide +kernel)

def r33 : Cut := fromMask Box0.m33 [-9, -7, -6, -4, -3, -2, -1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 1, 2, 3, 4, 5, 7, 9]
  17955 (by decide +kernel) (by decide +kernel)

def r34 : Cut := fromMask Box0.m34 [-9, -7, -5, -4, -3, -2, -1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -2, -1, 0, 1, 2, 2, 4, 5, 7, 9]
  17578 (by decide +kernel) (by decide +kernel)

def r35 : Cut := fromMask Box0.m35 [-6, -4, -2, 0, 1, 2, 2, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, -1, 0, 2, 4, 6]
  6216 (by decide +kernel) (by decide +kernel)

def r36 : Cut := fromMask Box0.m36 [-8, -6, -4, -3, -2, -1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 0, 1, 2, 2, 4, 6, 8]
  13530 (by decide +kernel) (by decide +kernel)

def r37 : Cut := fromMask Box0.m37 [-8, -6, -4, -2, -1, -1, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, 0, 1, 1, 2, 4, 6, 8]
  13041 (by decide +kernel) (by decide +kernel)

def r38 : Cut := fromMask Box0.m38 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  16836 (by decide +kernel) (by decide +kernel)

def r39 : Cut := fromMask Box0.m39 [-10, -8, -6, -4, -3, -3, -2, -1, 0, 1, 3, 0, -1, 0, 0, 0, 1, 1, 0, -3, -1, 0, 1, 2, 2, 3, 4, 6, 8, 10]
  20706 (by decide +kernel) (by decide +kernel)

def r40 : Cut := fromMask Box0.m40 [-4, -2, 0, 2, 3, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -3, -1, 0, 2, 4]
  1770 (by decide +kernel) (by decide +kernel)

def r41 : Cut := fromMask Box0.m41 [-4, -2, 0, 2, 3, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -3, -1, 1, 2, 4]
  1830 (by decide +kernel) (by decide +kernel)

def r42 : Cut := fromMask Box0.m42 [-7, -5, -3, -2, -1, -1, 0, 1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0, 0, 1, 2, 4, 5, 7]
  11628 (by decide +kernel) (by decide +kernel)

def r43 : Cut := fromMask Box0.m43 [-8, -6, -4, -3, -2, -2, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 1, 1, 2, 3, 5, 7, 8]
  15753 (by decide +kernel) (by decide +kernel)

def r44 : Cut := fromMask Box0.m44 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 1, 2, 3, 4, 5, 7, 9]
  17391 (by decide +kernel) (by decide +kernel)

def r45 : Cut := fromMask Box0.m45 [-6, -4, -2, 0, 1, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -2, -2, -1, 0, 2, 4, 6]
  6216 (by decide +kernel) (by decide +kernel)

def r46 : Cut := fromMask Box0.m46 [-9, -7, -5, -3, -3, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 1, 2, 3, 4, 5, 7, 9]
  17578 (by decide +kernel) (by decide +kernel)

def r47 : Cut := fromMask Box0.m47 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 1, 0, -2, -1, 0, 1, 2, 2, 4, 5, 7, 9]
  17205 (by decide +kernel) (by decide +kernel)

def r48 : Cut := fromMask Box0.m48 [-6, -4, -2, 0, 1, 0, 1, -2, -1, 0, 1, 1, 1, 0, 0, 0, -1, -1, -1, 0, 0, 2, 2, -1, -1, -1, 0, 2, 4, 6]
  7021 (by decide +kernel) (by decide +kernel)

def r49 : Cut := fromMask Box0.m49 [-6, -4, -2, 0, 1, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, 2, 3, 5]
  6105 (by decide +kernel) (by decide +kernel)

def r50 : Cut := fromMask Box0.m50 [-6, -4, -2, 0, 1, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, -1, 0, 2, 4, 5]
  6216 (by decide +kernel) (by decide +kernel)

def r51 : Cut := fromMask Box0.m51 [-8, -6, -4, -3, -2, -1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 1, 2, 3, 4, 6, 8]
  13695 (by decide +kernel) (by decide +kernel)

def r52 : Cut := fromMask Box0.m52 [-4, -2, 0, 2, 3, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -3, -2, 0, 2, 4]
  1770 (by decide +kernel) (by decide +kernel)

def r53 : Cut := fromMask Box0.m53 [-9, -7, -5, -4, -2, -2, -1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 1, 2, 2, 4, 5, 7, 9]
  17205 (by decide +kernel) (by decide +kernel)

def r54 : Cut := fromMask Box0.m54 [-8, -6, -4, -2, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 0, 1, 2, 2, 4, 6, 8]
  13366 (by decide +kernel) (by decide +kernel)

def r55 : Cut := fromMask Box0.m55 [-5, -3, -1, 1, 2, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -2, -1, 1, 3, 5]
  3741 (by decide +kernel) (by decide +kernel)

def r56 : Cut := fromMask Box0.m56 [-10, -8, -6, -4, -3, -3, -2, -1, 0, 1, 2, 0, -1, 0, 0, 0, 0, 1, 1, -3, -1, 0, 1, 2, 3, 3, 4, 6, 8, 10]
  21115 (by decide +kernel) (by decide +kernel)

def r57 : Cut := fromMask Box0.m57 [-5, -3, -1, 1, 2, 2, -2, -2, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 2, 0, -2, -2, 0, 1, 3, 5]
  4186 (by decide +kernel) (by decide +kernel)

def r58 : Cut := fromMask Box0.m58 [-5, -3, -1, 1, 2, 2, -2, -2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 0, -2, -2, 0, 1, 3, 5]
  4095 (by decide +kernel) (by decide +kernel)

def r59 : Cut := fromMask Box0.m59 [-7, -5, -3, -1, 0, 0, 0, 2, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, 0, 0, 1, 3, 5, 7]
  9591 (by decide +kernel) (by decide +kernel)

def r60 : Cut := fromMask Box0.m60 [-10, -8, -6, -4, -3, -3, -2, -1, 0, 1, 2, -1, -1, 0, 0, 0, 0, 1, 0, -2, -1, 0, 1, 2, 3, 3, 5, 6, 8, 10]
  21528 (by decide +kernel) (by decide +kernel)

def r61 : Cut := fromMask Box0.m61 [-7, -5, -4, -2, -1, -1, 0, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0, 1, 1, 2, 4, 5, 7]
  12403 (by decide +kernel) (by decide +kernel)

def r62 : Cut := fromMask Box0.m62 [-7, -5, -4, -2, -1, -1, 0, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 0, 1, 1, 2, 4, 6, 7]
  12561 (by decide +kernel) (by decide +kernel)

def r63 : Cut := fromMask Box0.m63 [-5, -3, -1, 0, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, -1, 0, 2, 4, 6]
  5995 (by decide +kernel) (by decide +kernel)

def r64 : Cut := fromMask Box0.m64 [-6, -4, -2, 0, 1, 1, 2, -2, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, -1, 0, 2, 4, 6]
  6441 (by decide +kernel) (by decide +kernel)

def r65 : Cut := fromMask Box0.m65 [-6, -4, -2, -1, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, 0, 0, 1, 3, 5, 7]
  9045 (by decide +kernel) (by decide +kernel)

def r66 : Cut := fromMask Box0.m66 [-10, -8, -6, -4, -3, -3, -2, -1, 0, 1, 3, -1, -1, 0, 0, 0, 0, 1, -1, -2, -1, 0, 1, 2, 3, 3, 5, 6, 8, 10]
  21321 (by decide +kernel) (by decide +kernel)

def r67 : Cut := fromMask Box0.m67 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, 0, -1, 0, 0, 0, 0, 0, -1, 1, 1, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  16836 (by decide +kernel) (by decide +kernel)

def r68 : Cut := fromMask Box0.m68 [-6, -4, -2, 0, 1, 1, 2, -2, -1, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 1, 2, -2, -1, -1, 0, 2, 4, 6]
  6555 (by decide +kernel) (by decide +kernel)

def r69 : Cut := fromMask Box0.m69 [-5, -3, -1, 1, 2, 2, -1, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 1, -2, -2, -1, 1, 3, 5]
  3916 (by decide +kernel) (by decide +kernel)

def r70 : Cut := fromMask Box0.m70 [-10, -8, -6, -4, -3, -3, -2, -1, 0, 1, 3, -1, -1, 0, 0, 0, 0, 1, 0, -2, -1, 0, 1, 2, 3, 3, 4, 6, 8, 10]
  21115 (by decide +kernel) (by decide +kernel)

def r71 : Cut := fromMask Box0.m71 [-8, -6, -4, -2, -1, -1, 0, 1, 2, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 1, 1, 2, 4, 5, 7]
  12561 (by decide +kernel) (by decide +kernel)

def r72 : Cut := fromMask Box0.m72 [-9, -7, -5, -4, -2, -2, -1, 0, 1, 2, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, -2, -1, 0, 1, 2, 2, 4, 5, 7, 9]
  17391 (by decide +kernel) (by decide +kernel)

def r73 : Cut := fromMask Box0.m73 [-4, -2, 0, 2, 3, 0, -1, -1, 0, 0, 1, 1, -1, -1, 0, 0, 1, 1, -1, -1, 0, 0, 1, 1, 0, -3, -2, 0, 2, 4]
  1431 (by decide +kernel) (by decide +kernel)

def r74 : Cut := fromMask Box0.m74 [-9, -7, -6, -4, -2, -2, -1, 0, 1, 2, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, -2, -1, 0, 1, 2, 2, 4, 5, 7, 9]
  17578 (by decide +kernel) (by decide +kernel)

def r75 : Cut := fromMask Box0.m75 [-7, -5, -3, -2, 0, 0, 1, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, 0, 0, 1, 3, 5, 7]
  9591 (by decide +kernel) (by decide +kernel)

def r76 : Cut := fromMask Box0.m76 [-10, -8, -6, -4, -3, -2, -1, 0, 1, 2, 3, 0, 0, -1, 0, 0, 0, 0, 0, -1, -2, 0, 0, 1, 2, 3, 4, 6, 7, 9]
  18721 (by decide +kernel) (by decide +kernel)

def r77 : Cut := fromMask Box0.m77 [-8, -6, -4, -2, -1, -1, 0, 1, 2, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, 0, 1, 1, -1, 0, 1, 1, 2, 3, 5, 7]
  11935 (by decide +kernel) (by decide +kernel)

def r78 : Cut := fromMask Box0.m78 [-5, -3, -1, 1, 2, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 2, -2, -2, -1, 1, 3, 5]
  3828 (by decide +kernel) (by decide +kernel)

def r79 : Cut := fromMask Box0.m79 [-4, -2, 0, 2, 3, 0, -1, -1, 0, 0, 1, 1, -1, -1, 0, 0, 1, 1, -1, -1, 0, 1, 1, 0, 0, -3, -2, 0, 2, 4]
  1378 (by decide +kernel) (by decide +kernel)

def r80 : Cut := fromMask Box0.m80 [-6, -4, -2, 0, 1, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, -1, -1, -1, 0, 2, 4, 6]
  6441 (by decide +kernel) (by decide +kernel)

def r81 : Cut := fromMask Box0.m81 [-7, -5, -3, -2, -1, -1, 0, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, 0, 1, 1, 2, 4, 6, 8]
  12561 (by decide +kernel) (by decide +kernel)

def r82 : Cut := fromMask Box0.m82 [-7, -5, -3, -1, -1, -1, 0, 1, -2, -1, 0, 1, 1, 0, 0, 0, -1, -1, -1, 1, 1, 0, -1, 0, 1, 1, 2, 4, 5, 7]
  11628 (by decide +kernel) (by decide +kernel)

def r83 : Cut := fromMask Box0.m83 [-4, -2, 0, 2, 3, -1, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -3, -1, 0, 2, 4]
  1830 (by decide +kernel) (by decide +kernel)

def r84 : Cut := fromMask Box0.m84 [-5, -3, -1, 1, 2, 2, -2, -2, -1, 0, 1, 1, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 1, -2, -2, -1, 1, 3, 5]
  4095 (by decide +kernel) (by decide +kernel)

def r85 : Cut := fromMask Box0.m85 [-9, -7, -5, -3, -2, -2, -1, 0, 0, 2, -1, -1, 0, 0, 0, 0, 1, 0, 1, 0, -2, -1, 0, 1, 2, 2, 4, 5, 7, 9]
  17391 (by decide +kernel) (by decide +kernel)

def r86 : Cut := fromMask Box0.m86 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  16653 (by decide +kernel) (by decide +kernel)

def r87 : Cut := fromMask Box0.m87 [-9, -7, -5, -4, -2, -2, -1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  17020 (by decide +kernel) (by decide +kernel)

def r88 : Cut := fromMask Box0.m88 [-5, -3, -1, 1, 2, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 1, -2, -2, -1, 1, 3, 5]
  3655 (by decide +kernel) (by decide +kernel)

def r89 : Cut := fromMask Box0.m89 [-9, -7, -5, -3, -2, -1, -1, 0, 1, 3, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, -1, 0, 1, 1, 2, 3, 4, 6, 8]
  15400 (by decide +kernel) (by decide +kernel)

def r90 : Cut := fromMask Box0.m90 [-9, -7, -5, -3, -2, -1, 0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 0, 1, 2, 2, 4, 6, 8]
  14028 (by decide +kernel) (by decide +kernel)

def r91 : Cut := fromMask Box0.m91 [-9, -7, -5, -3, -2, -1, -1, 0, 1, 3, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 1, 1, 2, 3, 4, 6, 8]
  15225 (by decide +kernel) (by decide +kernel)

def r92 : Cut := fromMask Box0.m92 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 2, 2, 3, 5, 6, 8]
  16110 (by decide +kernel) (by decide +kernel)

def r93 : Cut := fromMask Box0.m93 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 1, 2, 2, 3, 5, 7, 8]
  16653 (by decide +kernel) (by decide +kernel)

def r94 : Cut := fromMask Box0.m94 [-8, -6, -4, -2, -2, -1, -1, 0, 1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, 2, 3, 5, 6, 8]
  15051 (by decide +kernel) (by decide +kernel)

def r95 : Cut := fromMask Box0.m95 [-4, -2, 0, 2, 3, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -3, -2, 0, 2, 4]
  1653 (by decide +kernel) (by decide +kernel)

def r96 : Cut := fromMask Box0.m96 [-8, -6, -4, -2, -2, -1, -1, 0, 1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 2, 3, 5, 7, 8]
  15225 (by decide +kernel) (by decide +kernel)

def r97 : Cut := fromMask Box0.m97 [-8, -6, -4, -2, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 1, 2, 3, 4, 6, 8]
  13530 (by decide +kernel) (by decide +kernel)

def r98 : Cut := fromMask Box0.m98 [-10, -8, -6, -4, -3, -2, -1, -1, 1, 2, 3, 0, 0, 0, 0, 1, 0, 0, 0, 0, -2, -1, 0, 1, 2, 3, 4, 5, 7, 9]
  18528 (by decide +kernel) (by decide +kernel)

def r99 : Cut := fromMask Box0.m99 [-4, -2, 0, 2, 3, -1, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -3, -2, 0, 2, 4]
  1830 (by decide +kernel) (by decide +kernel)

def r100 : Cut := fromMask Box0.m100 [-5, -3, -1, 1, 2, 2, -2, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -2, -1, 1, 3, 5]
  3828 (by decide +kernel) (by decide +kernel)

def r101 : Cut := fromMask Box0.m101 [-10, -8, -6, -4, -3, -2, -1, 0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 1, 2, 3, 4, 5, 7, 9]
  18336 (by decide +kernel) (by decide +kernel)

def r102 : Cut := fromMask Box0.m102 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 1, -1, -1, 0, 0, 1, 3, 5, 6]
  9180 (by decide +kernel) (by decide +kernel)

def r103 : Cut := fromMask Box0.m103 [-9, -7, -5, -4, -3, -3, -2, -1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 1, 1, -3, -1, 0, 1, 2, 3, 3, 4, 6, 8, 10]
  20503 (by decide +kernel) (by decide +kernel)

def r104 : Cut := fromMask Box0.m104 [-5, -3, -1, 1, 2, 2, -1, -2, -1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, -1, 0, 1, 2, 1, -2, -2, 0, 1, 3, 5]
  4278 (by decide +kernel) (by decide +kernel)

def r105 : Cut := fromMask Box0.m105 [-6, -4, -3, -1, 0, 0, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 0, 0, 1, 3, 5, 6]
  9045 (by decide +kernel) (by decide +kernel)

def r106 : Cut := fromMask Box0.m106 [-5, -3, -1, 1, 2, 2, -1, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 2, 1, -2, -2, 0, 1, 3, 5]
  4095 (by decide +kernel) (by decide +kernel)

def r107 : Cut := fromMask Box0.m107 [-8, -6, -4, -2, -1, -1, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 0, 1, 2, 2, 4, 6, 8]
  13203 (by decide +kernel) (by decide +kernel)

def r108 : Cut := fromMask Box0.m108 [-9, -7, -5, -4, -2, -2, -1, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  16836 (by decide +kernel) (by decide +kernel)

def r109 : Cut := fromMask Box0.m109 [-8, -6, -4, -2, -1, -1, 0, 1, 2, -1, -1, 1, 0, 0, 0, 0, 0, -1, 0, 1, 1, -1, -1, 0, 1, 1, 2, 4, 6, 7]
  12720 (by decide +kernel) (by decide +kernel)

def r110 : Cut := fromMask Box0.m110 [-10, -8, -6, -5, -3, -3, -2, -1, 0, 1, 3, 1, -1, 0, 0, 0, 0, 1, 0, -3, -1, 0, 1, 2, 3, 3, 4, 6, 8, 10]
  21115 (by decide +kernel) (by decide +kernel)

def r111 : Cut := fromMask Box0.m111 [-4, -2, 0, 2, 3, 0, 0, -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, 1, 0, 0, -3, -2, 0, 2, 4]
  1081 (by decide +kernel) (by decide +kernel)

def r112 : Cut := fromMask Box0.m112 [-9, -7, -5, -4, -3, -2, -1, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  17205 (by decide +kernel) (by decide +kernel)

def r113 : Cut := fromMask Box0.m113 [-6, -4, -2, 0, 1, 1, 1, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, -1, 0, 2, 4, 6]
  6441 (by decide +kernel) (by decide +kernel)

def r114 : Cut := fromMask Box0.m114 [-5, -3, -1, 0, 2, 2, 0, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 2, -2, -2, -1, 1, 3, 5]
  4005 (by decide +kernel) (by decide +kernel)

def r115 : Cut := fromMask Box0.m115 [-8, -6, -4, -2, -1, -1, 0, 1, 2, -1, -1, 1, 0, 0, 0, 0, 0, -1, 0, 0, 1, -2, -1, 0, 1, 2, 2, 4, 6, 8]
  13041 (by decide +kernel) (by decide +kernel)

def r116 : Cut := fromMask Box0.m116 [-4, -2, 0, 2, 3, -1, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -3, -2, 0, 2, 4]
  1830 (by decide +kernel) (by decide +kernel)

def r117 : Cut := fromMask Box0.m117 [-3, -1, 1, 3, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 2]
  66 (by decide +kernel) (by decide +kernel)

def r118 : Cut := fromMask Box0.m118 [-8, -6, -4, -3, -2, -2, -1, 0, 1, -1, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 0, 1, 2, 2, 3, 5, 6, 8]
  15753 (by decide +kernel) (by decide +kernel)

def r119 : Cut := fromMask Box0.m119 [-5, -3, -1, 1, 2, 2, -2, -1, -1, 0, 1, -1, 1, 0, 0, 1, 0, -1, -1, 0, 0, 1, 2, 0, -2, -2, 0, 1, 3, 5]
  4278 (by decide +kernel) (by decide +kernel)

def r120 : Cut := fromMask Box0.m120 [-6, -4, -2, 0, 1, 1, 2, -2, -1, 0, 0, -1, 1, 0, 0, 0, 1, -1, -1, 0, 0, 1, 2, -1, -1, -1, 0, 2, 4, 6]
  6786 (by decide +kernel) (by decide +kernel)

def r121 : Cut := fromMask Box0.m121 [-7, -5, -3, -2, -1, 0, 0, 1, -1, -1, 0, -1, 1, 0, 0, 0, -1, 0, -1, 1, 1, 0, -1, 0, 1, 1, 2, 4, 5, 7]
  11781 (by decide +kernel) (by decide +kernel)

def r122 : Cut := fromMask Box0.m122 [-6, -4, -2, 0, 1, 0, 2, -2, -1, 0, 1, -1, 1, 0, 0, -1, 0, -1, -1, 0, 1, 2, 1, -1, -1, -1, 1, 2, 4, 6]
  7260 (by decide +kernel) (by decide +kernel)

def r123 : Cut := fromMask Box0.m123 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, 0, -1, 0, 0, 0, 0, 0, -1, 1, 0, -2, -1, 0, 1, 2, 2, 4, 5, 7, 9]
  17020 (by decide +kernel) (by decide +kernel)

def r124 : Cut := fromMask Box0.m124 [-8, -6, -4, -2, -1, -1, 0, 1, 2, -1, -1, 0, 1, 0, 0, 0, 0, 0, -1, 1, 1, -1, -1, 0, 1, 1, 2, 4, 6, 7]
  12720 (by decide +kernel) (by decide +kernel)

def r125 : Cut := fromMask Box0.m125 [-9, -7, -5, -4, -2, -2, -1, 0, 1, 2, 0, -1, 1, 0, 0, 0, 0, 0, 1, 0, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  17020 (by decide +kernel) (by decide +kernel)

def r126 : Cut := fromMask Box0.m126 [-5, -3, -1, 1, 2, 2, -2, -2, -1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 2, -2, -2, -1, 1, 3, 5]
  4095 (by decide +kernel) (by decide +kernel)

def r127 : Cut := fromMask Box0.m127 [-9, -7, -5, -3, -2, -1, -1, 0, 1, 2, -1, 0, -2, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 2, 2, 4, 5, 7, 9]
  17020 (by decide +kernel) (by decide +kernel)

def r128 : Cut := fromMask Box0.m128 [-9, -7, -5, -3, -2, -1, -1, 0, 1, 2, -1, -1, -2, 0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 1, 2, 2, 4, 5, 7, 9]
  17205 (by decide +kernel) (by decide +kernel)

def r129 : Cut := fromMask Box0.m129 [-4, -2, 0, 2, 3, -1, -1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -3, -1, 0, 2, 4]
  1711 (by decide +kernel) (by decide +kernel)

def r130 : Cut := fromMask Box0.m130 [-7, -5, -3, -2, -1, -1, 1, 1, -1, -1, 0, 1, -1, 0, 0, 0, -1, -1, 0, 1, 1, -2, -1, 0, 1, 1, 2, 4, 6, 8]
  12090 (by decide +kernel) (by decide +kernel)

def r131 : Cut := fromMask Box0.m131 [-8, -6, -4, -3, -2, -1, -1, 0, 1, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 1, 1, 2, 3, 5, 7, 8]
  15576 (by decide +kernel) (by decide +kernel)

def r132 : Cut := fromMask Box0.m132 [-5, -3, -1, 1, 2, 2, -1, -2, 0, 0, 0, 1, -1, 0, 0, 0, 1, 0, -1, -1, 0, 0, 2, 1, -2, -2, 0, 1, 3, 5]
  4186 (by decide +kernel) (by decide +kernel)

def r133 : Cut := fromMask Box0.m133 [-5, -3, -1, 1, 2, 2, -2, -2, 0, 0, 1, 1, -1, 0, 0, 0, 0, -1, -1, -1, 1, 1, 2, 1, -2, -2, 0, 1, 3, 5]
  4465 (by decide +kernel) (by decide +kernel)

def r134 : Cut := fromMask Box0.m134 [-10, -8, -6, -4, -3, -3, -2, -1, 0, 1, 3, 0, -1, 0, 0, 0, 0, 1, -1, -3, -1, 0, 1, 2, 3, 3, 5, 6, 8, 10]
  21115 (by decide +kernel) (by decide +kernel)

def r135 : Cut := fromMask Box0.m135 [-5, -3, -1, 1, 2, 2, -1, -1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -3, -2, -1, 1, 3, 5]
  3570 (by decide +kernel) (by decide +kernel)

def r136 : Cut := fromMask Box0.m136 [-8, -6, -4, -3, -2, -1, -1, 0, 1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0, -1, 0, 1, 1, 2, 3, 5, 6, 8]
  15225 (by decide +kernel) (by decide +kernel)

def r137 : Cut := fromMask Box0.m137 [-4, -2, 0, 2, 3, 0, -1, -1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -3, -1, 0, 2, 4]
  1653 (by decide +kernel) (by decide +kernel)

def r138 : Cut := fromMask Box0.m138 [-8, -6, -5, -3, -2, -1, -1, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 1, 2, 2, 4, 5, 7, 9]
  16471 (by decide +kernel) (by decide +kernel)

def r139 : Cut := fromMask Box0.m139 [-9, -7, -5, -4, -2, -2, -1, 0, 1, 2, 0, -1, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  17205 (by decide +kernel) (by decide +kernel)

def r140 : Cut := fromMask Box0.m140 [-8, -6, -4, -2, -1, -1, 0, 1, 2, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 1, 1, 2, 4, 6, 7]
  12720 (by decide +kernel) (by decide +kernel)

def r141 : Cut := fromMask Box0.m141 [-8, -6, -4, -2, -1, -1, 0, 1, 2, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, -2, -1, 0, 1, 1, 2, 4, 6, 8]
  12880 (by decide +kernel) (by decide +kernel)

def r142 : Cut := fromMask Box0.m142 [-6, -4, -2, 0, 1, 1, 2, -1, -2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, -1, 0, 2, 4, 6]
  6441 (by decide +kernel) (by decide +kernel)

def r143 : Cut := fromMask Box0.m143 [-10, -8, -6, -4, -3, -3, -2, -1, 0, 1, 3, 0, -1, 1, 0, 0, 0, 1, 0, -3, -1, -1, 1, 2, 3, 3, 4, 6, 8, 10]
  20706 (by decide +kernel) (by decide +kernel)

def r144 : Cut := fromMask Box0.m144 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 3, 4, 6]
  9045 (by decide +kernel) (by decide +kernel)

def r145 : Cut := fromMask Box0.m145 [-7, -5, -3, -1, 0, 0, 1, 1, -1, -1, 0, 0, 0, 2, 0, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 3, 4, 6]
  9180 (by decide +kernel) (by decide +kernel)

def r146 : Cut := fromMask Box0.m146 [-9, -7, -5, -4, -2, -2, -1, 0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, -3, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  16836 (by decide +kernel) (by decide +kernel)

def r147 : Cut := fromMask Box0.m147 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, 0, 0, 1, 1, 0, 0, 0, -1, 0, 0, -1, -1, 0, 1, 2, 2, 3, 5, 6, 8]
  15931 (by decide +kernel) (by decide +kernel)

def r148 : Cut := fromMask Box0.m148 [-7, -5, -3, -1, 0, 0, 1, 1, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 0, 0, 1, 3, 5, 6]
  9453 (by decide +kernel) (by decide +kernel)

def r149 : Cut := fromMask Box0.m149 [-9, -7, -5, -3, -2, -1, -1, 0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 2, 3, 5, 6, 8]
  15576 (by decide +kernel) (by decide +kernel)

def r150 : Cut := fromMask Box0.m150 [-4, -2, 0, 2, 3, 0, -1, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 1, 0, -3, -2, 0, 2, 4]
  1485 (by decide +kernel) (by decide +kernel)

def r151 : Cut := fromMask Box0.m151 [-10, -8, -6, -4, -3, -2, -2, -1, 0, 1, 3, 0, -1, -1, 0, 0, 0, 1, 0, -3, -1, 0, 1, 2, 3, 3, 4, 6, 8, 10]
  20706 (by decide +kernel) (by decide +kernel)

def r152 : Cut := fromMask Box0.m152 [-9, -7, -5, -3, -3, -2, -1, 0, 1, 2, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, -2, 0, 0, 1, 2, 3, 4, 5, 7, 9]
  17766 (by decide +kernel) (by decide +kernel)

def r153 : Cut := fromMask Box0.m153 [-7, -5, -4, -2, -1, -1, 0, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, 0, 1, 1, 2, 4, 6, 8]
  12720 (by decide +kernel) (by decide +kernel)

def r154 : Cut := fromMask Box0.m154 [-6, -4, -2, 0, 1, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 2, -2, -1, -1, 0, 2, 4, 6]
  6441 (by decide +kernel) (by decide +kernel)

def r155 : Cut := fromMask Box0.m155 [-4, -2, 0, 2, 3, 0, -1, -1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -3, -2, 0, 2, 4]
  1596 (by decide +kernel) (by decide +kernel)

def r156 : Cut := fromMask Box0.m156 [-4, -2, 0, 2, 3, -1, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -3, -1, 0, 2, 4]
  1711 (by decide +kernel) (by decide +kernel)

def r157 : Cut := fromMask Box0.m157 [-8, -6, -4, -2, -2, -1, 0, 1, 2, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, -2, -1, 0, 1, 2, 3, 4, 6, 8]
  13695 (by decide +kernel) (by decide +kernel)

def r158 : Cut := fromMask Box0.m158 [-5, -3, -1, 1, 2, 2, -2, -2, -1, 0, 1, 1, 1, -1, 0, 0, 0, 0, -1, -1, 0, 1, 2, 1, -2, -2, 0, 1, 3, 5]
  4465 (by decide +kernel) (by decide +kernel)

def r159 : Cut := fromMask Box0.m159 [-7, -5, -4, -2, -1, -1, 0, 1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 2, -2, -1, 0, 1, 1, 2, 4, 6, 8]
  12880 (by decide +kernel) (by decide +kernel)

def r160 : Cut := fromMask Box0.m160 [-5, -3, -1, 1, 2, 2, -1, -1, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -2, -1, 1, 3, 5]
  3655 (by decide +kernel) (by decide +kernel)

def r161 : Cut := fromMask Box0.m161 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, -1, -1, 0, -1, 0, 0, 0, 0, 1, 0, -2, 0, 0, 1, 2, 2, 4, 5, 7, 9]
  17391 (by decide +kernel) (by decide +kernel)

def r162 : Cut := fromMask Box0.m162 [-5, -3, -1, 1, 2, 2, -1, -1, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 2, 1, -2, -2, -1, 1, 3, 5]
  3741 (by decide +kernel) (by decide +kernel)

def r163 : Cut := fromMask Box0.m163 [-8, -6, -4, -3, -2, -2, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 2, 2, 3, 5, 6, 8]
  15400 (by decide +kernel) (by decide +kernel)

def r164 : Cut := fromMask Box0.m164 [-9, -7, -5, -3, -3, -2, -1, 0, 1, 2, -1, 0, 0, -1, 0, 0, 0, 0, 0, -1, -2, 0, 0, 1, 2, 3, 4, 6, 7, 9]
  17955 (by decide +kernel) (by decide +kernel)

def r165 : Cut := fromMask Box0.m165 [-8, -6, -4, -2, -2, -1, 0, 0, 1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, 2, 3, 4, 6, 8]
  14365 (by decide +kernel) (by decide +kernel)

def r166 : Cut := fromMask Box0.m166 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 1, 1, 0, -1, 0, 0, 1, 3, 4, 6]
  9045 (by decide +kernel) (by decide +kernel)

def r167 : Cut := fromMask Box0.m167 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 1, 1, -1, -1, 0, 0, 1, 3, 5, 6]
  9180 (by decide +kernel) (by decide +kernel)

def r168 : Cut := fromMask Box0.m168 [-8, -6, -4, -3, -2, -1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -2, -1, 0, 1, 2, 3, 4, 6, 8]
  13861 (by decide +kernel) (by decide +kernel)

def r169 : Cut := fromMask Box0.m169 [-8, -6, -4, -2, -1, -1, 0, 0, 2, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, -2, -1, 0, 1, 1, 2, 4, 6, 8]
  13203 (by decide +kernel) (by decide +kernel)

def r170 : Cut := fromMask Box0.m170 [-4, -2, 0, 2, 3, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 1, 1, 0, -3, -2, 0, 2, 4]
  1596 (by decide +kernel) (by decide +kernel)

def r171 : Cut := fromMask Box0.m171 [-6, -4, -2, 0, 1, 1, 2, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 1, 1, -1, -1, -1, 0, 2, 4, 5]
  6105 (by decide +kernel) (by decide +kernel)

def r172 : Cut := fromMask Box0.m172 [-7, -5, -3, -1, 0, 0, 1, 2, -2, -1, 0, 0, 0, 0, 2, 0, 0, 0, 0, -1, 1, 1, -1, -1, 0, 0, 1, 3, 5, 6]
  9316 (by decide +kernel) (by decide +kernel)

def r173 : Cut := fromMask Box0.m173 [-9, -7, -5, -4, -2, -2, -2, 0, 1, 2, 0, -1, 0, 0, 1, 0, 0, 0, 1, 1, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  17391 (by decide +kernel) (by decide +kernel)

def r174 : Cut := fromMask Box0.m174 [-10, -8, -6, -4, -3, -2, -2, -1, 0, 2, 3, 0, 0, 0, 1, 0, 1, 0, 0, -1, -2, -1, 0, 2, 2, 3, 4, 6, 7, 9]
  19306 (by decide +kernel) (by decide +kernel)

def r175 : Cut := fromMask Box0.m175 [-10, -8, -6, -4, -3, -2, -2, 0, 1, 2, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2, -1, 0, 1, 2, 3, 4, 5, 7, 9]
  18528 (by decide +kernel) (by decide +kernel)

def r176 : Cut := fromMask Box0.m176 [-8, -6, -4, -2, -1, -1, 0, 0, 2, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, -1, -1, 0, 1, 1, 2, 4, 6, 7]
  13041 (by decide +kernel) (by decide +kernel)

def r177 : Cut := fromMask Box0.m177 [-8, -6, -4, -2, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, -1, -1, 0, 1, 1, 3, 4, 6, 8]
  13530 (by decide +kernel) (by decide +kernel)

def r178 : Cut := fromMask Box0.m178 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, -1, -1, 0, 0, -1, 0, 0, 0, 1, 0, -2, -1, 1, 1, 2, 2, 4, 5, 7, 9]
  17391 (by decide +kernel) (by decide +kernel)

def r179 : Cut := fromMask Box0.m179 [-6, -4, -2, 0, 1, 1, 2, -1, -1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, -1, 0, 2, 4, 6]
  6216 (by decide +kernel) (by decide +kernel)

def r180 : Cut := fromMask Box0.m180 [-5, -3, -1, 1, 2, 2, -1, -1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -2, -1, 1, 3, 5]
  3655 (by decide +kernel) (by decide +kernel)

def r181 : Cut := fromMask Box0.m181 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2, 0, -2, -1, 0, 0, 2, 3, 5, 7]
  9730 (by decide +kernel) (by decide +kernel)

def r182 : Cut := fromMask Box0.m182 [-4, -2, 0, 2, 3, 0, -1, -1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -3, -2, 0, 2, 4]
  1540 (by decide +kernel) (by decide +kernel)

def r183 : Cut := fromMask Box0.m183 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2, 1, -2, -1, 0, 0, 1, 3, 5, 7]
  9591 (by decide +kernel) (by decide +kernel)

def r184 : Cut := fromMask Box0.m184 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, -1, -1, 0, 0, -1, 0, 0, 0, 0, 0, -2, -1, 1, 1, 2, 3, 4, 5, 7, 9]
  17578 (by decide +kernel) (by decide +kernel)

def r185 : Cut := fromMask Box0.m185 [-4, -2, 0, 2, 3, 0, -1, -1, 0, 0, 1, 0, 0, 0, -1, 0, 1, 0, -1, 0, 0, 0, 1, 1, 0, -3, -2, 0, 2, 4]
  1485 (by decide +kernel) (by decide +kernel)

def r186 : Cut := fromMask Box0.m186 [-7, -5, -3, -2, -1, -1, 0, 1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, -1, 1, 1, -2, -1, 0, 1, 1, 2, 4, 6, 8]
  12090 (by decide +kernel) (by decide +kernel)

def r187 : Cut := fromMask Box0.m187 [-8, -6, -4, -2, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 2, 3, 4, 6, 8]
  13695 (by decide +kernel) (by decide +kernel)

def r188 : Cut := fromMask Box0.m188 [-5, -3, -1, 1, 2, 2, -1, -1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 2, 1, -2, -2, -1, 1, 3, 5]
  3741 (by decide +kernel) (by decide +kernel)

def r189 : Cut := fromMask Box0.m189 [-9, -7, -6, -4, -3, -2, -1, -1, 1, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, -2, -1, 0, 1, 2, 2, 4, 5, 7, 9]
  17955 (by decide +kernel) (by decide +kernel)

def r190 : Cut := fromMask Box0.m190 [-8, -6, -4, -2, -1, -1, 0, 1, 1, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, -1, -1, 0, 1, 1, 2, 4, 6, 7]
  13041 (by decide +kernel) (by decide +kernel)

def r191 : Cut := fromMask Box0.m191 [-5, -3, -1, 1, 2, 2, -1, -2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 1, 1, -2, -2, -1, 1, 3, 5]
  3741 (by decide +kernel) (by decide +kernel)

def r192 : Cut := fromMask Box0.m192 [-6, -4, -2, 0, 1, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 1, 1, -2, -1, -1, 0, 2, 4, 6]
  6216 (by decide +kernel) (by decide +kernel)

def r193 : Cut := fromMask Box0.m193 [-5, -3, -1, 1, 2, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 1, 1, -2, -2, -1, 1, 3, 5]
  3655 (by decide +kernel) (by decide +kernel)

def r194 : Cut := fromMask Box0.m194 [-4, -2, 0, 2, 3, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 1, 1, 0, -3, -2, 0, 2, 4]
  1540 (by decide +kernel) (by decide +kernel)

def r195 : Cut := fromMask Box0.m195 [-8, -6, -4, -2, -1, -1, 0, 1, 1, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, -1, -1, 0, 1, 2, 2, 4, 6, 7]
  13203 (by decide +kernel) (by decide +kernel)

def r196 : Cut := fromMask Box0.m196 [-9, -7, -5, -4, -2, -2, -1, -1, 1, 2, 0, -1, 0, 0, 0, 1, 0, 0, 1, 1, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  17391 (by decide +kernel) (by decide +kernel)

def r197 : Cut := fromMask Box0.m197 [-8, -6, -4, -2, -1, -1, 0, 1, 1, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, -2, -1, 0, 1, 2, 2, 4, 6, 8]
  13366 (by decide +kernel) (by decide +kernel)

def r198 : Cut := fromMask Box0.m198 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 1, 2, 2, 4, 5, 7, 9]
  17020 (by decide +kernel) (by decide +kernel)

def r199 : Cut := fromMask Box0.m199 [-6, -4, -2, 0, 1, 1, 2, -1, -1, 0, 0, 1, 0, 0, 0, -2, 0, 0, 0, 0, 1, 1, 1, -2, -1, -1, 0, 2, 4, 6]
  6328 (by decide +kernel) (by decide +kernel)

def r200 : Cut := fromMask Box0.m200 [-8, -6, -4, -2, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -2, 0, 0, 1, 2, 3, 4, 6, 8]
  13695 (by decide +kernel) (by decide +kernel)

def r201 : Cut := fromMask Box0.m201 [-6, -4, -3, -1, 0, 0, 1, 0, -1, -1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 1, -2, -1, 0, 0, 1, 3, 5, 7]
  9045 (by decide +kernel) (by decide +kernel)

def r202 : Cut := fromMask Box0.m202 [-7, -5, -3, -1, -1, -1, 0, 1, -2, 0, 0, 1, 1, 1, 0, -1, -1, -1, -1, 0, 1, 0, -1, 0, 1, 1, 2, 4, 5, 7]
  11325 (by decide +kernel) (by decide +kernel)

def r203 : Cut := fromMask Box0.m203 [-6, -4, -2, 0, 1, 1, 2, -1, -1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 1, -2, -1, -1, 0, 2, 4, 6]
  6216 (by decide +kernel) (by decide +kernel)

def r204 : Cut := fromMask Box0.m204 [-4, -2, 0, 2, 3, 0, 0, -1, -1, 0, 1, 1, 0, 0, 0, -1, 0, 1, -1, -1, 0, 1, 1, 0, 0, -3, -2, 0, 2, 4]
  1176 (by decide +kernel) (by decide +kernel)

def r205 : Cut := fromMask Box0.m205 [-5, -3, -2, 0, 1, 1, 0, -1, -1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 1, -2, -1, -1, 0, 2, 4, 6]
  5995 (by decide +kernel) (by decide +kernel)

def r206 : Cut := fromMask Box0.m206 [-9, -7, -6, -4, -3, -2, -2, 0, 0, 2, 1, 0, -1, -1, 0, -1, 1, 0, 0, -3, -1, 0, 1, 2, 2, 3, 4, 6, 8, 10]
  19701 (by decide +kernel) (by decide +kernel)

def r207 : Cut := fromMask Box0.m207 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 1, 0, 0, 0, 0, -2, 0, 0, 0, 0, 1, 2, -2, -1, 0, 0, 1, 3, 5, 7]
  9453 (by decide +kernel) (by decide +kernel)

def r208 : Cut := fromMask Box0.m208 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 2, -2, -1, 0, 0, 1, 3, 5, 7]
  9591 (by decide +kernel) (by decide +kernel)

def r209 : Cut := fromMask Box0.m209 [-7, -5, -4, -2, -1, -1, 0, 1, 0, -1, -1, 0, 0, 0, 0, -1, 0, 0, 0, 1, 1, -2, 0, 0, 1, 1, 2, 4, 6, 8]
  12880 (by decide +kernel) (by decide +kernel)

def r210 : Cut := fromMask Box0.m210 [-4, -2, 0, 2, 3, 0, -1, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 1, 0, -3, -2, 0, 2, 4]
  1540 (by decide +kernel) (by decide +kernel)

def r211 : Cut := fromMask Box0.m211 [-9, -7, -5, -3, -3, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, -1, 0, 0, 0, -1, -2, -1, 0, 2, 2, 3, 4, 6, 7, 9]
  17955 (by decide +kernel) (by decide +kernel)

def r212 : Cut := fromMask Box0.m212 [-4, -2, 0, 2, 3, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 1, 1, -3, -2, 0, 2, 4]
  1653 (by decide +kernel) (by decide +kernel)

def r213 : Cut := fromMask Box0.m213 [-4, -2, 0, 2, 3, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 1, 1, 0, -3, -2, 0, 2, 4]
  1596 (by decide +kernel) (by decide +kernel)

def r214 : Cut := fromMask Box0.m214 [-8, -6, -4, -2, -2, -1, 0, 1, 2, -2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, -2, -1, 0, 1, 1, 2, 4, 6, 8]
  13366 (by decide +kernel) (by decide +kernel)

def r215 : Cut := fromMask Box0.m215 [-8, -6, -4, -2, -1, -1, 0, 1, 2, -2, -1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, -2, -1, 0, 1, 1, 2, 4, 6, 8]
  13203 (by decide +kernel) (by decide +kernel)

def r216 : Cut := fromMask Box0.m216 [-9, -7, -5, -4, -2, -2, -1, 0, 0, 2, 0, -1, 0, 0, 0, 0, 1, 0, 1, 1, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  17391 (by decide +kernel) (by decide +kernel)

def r217 : Cut := fromMask Box0.m217 [-10, -8, -6, -4, -3, -3, -2, -1, 0, 1, 3, 0, -1, 0, 0, 0, 1, 1, 0, -1, -1, 0, 1, 2, 2, 3, 4, 6, 7, 9]
  20301 (by decide +kernel) (by decide +kernel)

def r218 : Cut := fromMask Box0.m218 [-5, -3, -1, 1, 2, 2, -1, -2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 1, -2, -2, -1, 1, 3, 5]
  3741 (by decide +kernel) (by decide +kernel)

def r219 : Cut := fromMask Box0.m219 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, 0, 0, 1, 0, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 2, 2, 3, 4, 6, 8]
  15753 (by decide +kernel) (by decide +kernel)

def r220 : Cut := fromMask Box0.m220 [-9, -7, -6, -4, -3, -2, -1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, -2, -1, 0, 1, 2, 3, 4, 5, 7, 9]
  18145 (by decide +kernel) (by decide +kernel)

def r221 : Cut := fromMask Box0.m221 [-9, -7, -5, -4, -2, -2, -1, 0, 0, 2, 0, -1, 0, 0, 0, 0, 1, 0, 0, 1, -2, -1, 0, 1, 2, 3, 3, 5, 7, 9]
  17578 (by decide +kernel) (by decide +kernel)

def r222 : Cut := fromMask Box0.m222 [-9, -7, -5, -4, -3, -2, -1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, -2, -1, 0, 1, 2, 3, 3, 5, 7, 9]
  17766 (by decide +kernel) (by decide +kernel)

def r223 : Cut := fromMask Box0.m223 [-5, -3, -1, 1, 2, 2, -2, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 0, -2, -2, 0, 1, 3, 5]
  4005 (by decide +kernel) (by decide +kernel)

def r224 : Cut := fromMask Box0.m224 [-8, -6, -4, -2, -2, -1, 0, 1, 2, -1, 1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, -2, -1, 1, 1, 2, 3, 4, 6, 8]
  13530 (by decide +kernel) (by decide +kernel)

def r225 : Cut := fromMask Box0.m225 [-6, -4, -2, 0, 1, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 2, 1, -1, -1, -1, 0, 2, 4, 6]
  6555 (by decide +kernel) (by decide +kernel)

def r226 : Cut := fromMask Box0.m226 [-7, -5, -4, -2, -1, -1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, -2, -1, 0, 1, 1, 2, 4, 6, 8]
  12561 (by decide +kernel) (by decide +kernel)

def r227 : Cut := fromMask Box0.m227 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 3, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, -2, -1, 0, 1, 2, 2, 4, 5, 7, 9]
  16836 (by decide +kernel) (by decide +kernel)

def r228 : Cut := fromMask Box0.m228 [-8, -6, -4, -2, -1, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, -2, -1, 0, 1, 1, 3, 4, 6, 8]
  13041 (by decide +kernel) (by decide +kernel)

def r229 : Cut := fromMask Box0.m229 [-5, -3, -1, 1, 2, 2, -2, -2, 0, 0, 1, 1, 0, 0, 0, 0, -1, 0, -1, -1, 1, 0, 2, 1, -2, -2, 0, 1, 3, 5]
  4278 (by decide +kernel) (by decide +kernel)

def r230 : Cut := fromMask Box0.m230 [-6, -4, -2, 0, 1, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 2, 1, -2, -1, -1, 0, 2, 4, 6]
  6441 (by decide +kernel) (by decide +kernel)

def r231 : Cut := fromMask Box0.m231 [-6, -4, -3, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 1, 1, -2, -1, 0, 0, 1, 3, 5, 7]
  9045 (by decide +kernel) (by decide +kernel)

def r232 : Cut := fromMask Box0.m232 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 1, -1, -1, 0, 0, 1, 3, 5, 7]
  9591 (by decide +kernel) (by decide +kernel)

def r233 : Cut := fromMask Box0.m233 [-8, -6, -4, -2, -2, -1, 0, 1, 2, -1, 1, 0, 0, 0, 0, 0, -2, 0, 0, 1, 0, -2, -1, 1, 1, 1, 3, 4, 6, 8]
  13366 (by decide +kernel) (by decide +kernel)

def r234 : Cut := fromMask Box0.m234 [-4, -2, 0, 2, 3, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -3, -1, 0, 2, 4]
  1770 (by decide +kernel) (by decide +kernel)

def r235 : Cut := fromMask Box0.m235 [-3, -1, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 2]
  66 (by decide +kernel) (by decide +kernel)

def r236 : Cut := fromMask Box0.m236 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 1, 1, 2, 3, 5, 6, 8]
  16110 (by decide +kernel) (by decide +kernel)

def r237 : Cut := fromMask Box0.m237 [-10, -8, -6, -4, -3, -2, -2, -1, 0, 1, 3, 0, 0, 0, 0, 0, 1, 1, 0, -1, -2, -1, 1, 2, 2, 3, 4, 6, 7, 9]
  19701 (by decide +kernel) (by decide +kernel)

def r238 : Cut := fromMask Box0.m238 [-4, -2, 0, 2, 3, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 1, 1, -3, -2, 0, 2, 4]
  1653 (by decide +kernel) (by decide +kernel)

def r239 : Cut := fromMask Box0.m239 [-8, -6, -4, -2, -1, -1, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 0, 1, 1, 2, 4, 6, 7]
  12880 (by decide +kernel) (by decide +kernel)

def r240 : Cut := fromMask Box0.m240 [-9, -7, -5, -4, -2, -2, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, -2, -1, 0, 1, 1, 2, 3, 5, 7, 9]
  17020 (by decide +kernel) (by decide +kernel)

def r241 : Cut := fromMask Box0.m241 [-5, -3, -1, 1, 2, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 1, 1, -2, -2, -1, 1, 3, 5]
  3655 (by decide +kernel) (by decide +kernel)

def r242 : Cut := fromMask Box0.m242 [-5, -3, -1, 1, 2, 3, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 1, 1, -2, -2, -1, 1, 3, 5]
  3570 (by decide +kernel) (by decide +kernel)

def r243 : Cut := fromMask Box0.m243 [-9, -7, -5, -4, -2, -2, -1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0, 1, 1, 2, 3, 5, 7, 8]
  16653 (by decide +kernel) (by decide +kernel)

def r244 : Cut := fromMask Box0.m244 [-10, -8, -6, -4, -3, -3, -2, -1, 0, 1, 3, 0, -1, 0, 0, 0, 0, 1, 0, -2, -1, 0, 1, 2, 3, 3, 4, 6, 8, 9]
  20706 (by decide +kernel) (by decide +kernel)

def r245 : Cut := fromMask Box0.m245 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, 1, 1, 2, 3, 5, 6, 8]
  16290 (by decide +kernel) (by decide +kernel)

def r246 : Cut := fromMask Box0.m246 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, -2, 0, 0, 0, 2, 3, 5, 7]
  9730 (by decide +kernel) (by decide +kernel)

def r247 : Cut := fromMask Box0.m247 [-5, -3, -1, 1, 2, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 2, 1, -2, -2, -1, 1, 3, 5]
  3916 (by decide +kernel) (by decide +kernel)

def r248 : Cut := fromMask Box0.m248 [-7, -5, -4, -2, -1, -1, 0, 1, 0, -1, -1, 1, 0, 0, 0, 0, 0, -1, 0, 1, 1, -2, -1, 0, 1, 1, 2, 4, 6, 8]
  12561 (by decide +kernel) (by decide +kernel)

def r249 : Cut := fromMask Box0.m249 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, -2, 0, 0, 0, 1, 3, 5, 7]
  9591 (by decide +kernel) (by decide +kernel)

def r250 : Cut := fromMask Box0.m250 [-5, -3, -1, 1, 2, 2, -2, -2, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1, -1, -1, 0, 1, 2, 1, -2, -2, 0, 1, 3, 5]
  4278 (by decide +kernel) (by decide +kernel)

def r251 : Cut := fromMask Box0.m251 [-5, -3, -1, 1, 2, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 2, 0, -2, -2, 0, 1, 3, 5]
  4005 (by decide +kernel) (by decide +kernel)

def r252 : Cut := fromMask Box0.m252 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -2, -1, 0, 1, 2, 2, 4, 5, 7, 9]
  16836 (by decide +kernel) (by decide +kernel)

def r253 : Cut := fromMask Box0.m253 [-8, -6, -5, -3, -2, -2, -1, 0, 1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 0, 1, 2, 2, 3, 5, 6, 8]
  15931 (by decide +kernel) (by decide +kernel)

def r254 : Cut := fromMask Box0.m254 [-9, -7, -5, -4, -2, -2, -1, 0, 1, 2, 1, -1, 0, 0, 0, 0, 0, -1, 1, 1, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  17020 (by decide +kernel) (by decide +kernel)

def r255 : Cut := fromMask Box0.m255 [-8, -6, -4, -2, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -2, -1, 0, 1, 1, 3, 4, 6, 8]
  13366 (by decide +kernel) (by decide +kernel)

def r256 : Cut := fromMask Box0.m256 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -2, -1, 0, 1, 2, 3, 4, 5, 7, 9]
  17205 (by decide +kernel) (by decide +kernel)

def r257 : Cut := fromMask Box0.m257 [-4, -2, 0, 2, 3, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 1, 0, -3, -1, 0, 2, 4]
  1891 (by decide +kernel) (by decide +kernel)

def r258 : Cut := fromMask Box0.m258 [-7, -5, -4, -2, -1, -1, 0, 1, 0, -1, -1, 0, 1, 0, 0, 0, 0, 0, -1, 1, 1, -2, -1, 0, 1, 1, 2, 4, 6, 8]
  12561 (by decide +kernel) (by decide +kernel)

def r259 : Cut := fromMask Box0.m259 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, -2, -1, 1, 0, 1, 3, 5, 7]
  9591 (by decide +kernel) (by decide +kernel)

def r260 : Cut := fromMask Box0.m260 [-5, -3, -1, 1, 2, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 0, -2, -2, 0, 1, 3, 5]
  3916 (by decide +kernel) (by decide +kernel)

def r261 : Cut := fromMask Box0.m261 [-4, -2, 0, 2, 3, 0, 0, -1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, 1, 0, 0, 1, -4, -2, 0, 2, 4]
  990 (by decide +kernel) (by decide +kernel)

def r262 : Cut := fromMask Box0.m262 [-8, -6, -4, -2, -2, -1, 0, 1, 2, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 1, 1, -2, -1, 0, 1, 1, 2, 4, 6, 8]
  13041 (by decide +kernel) (by decide +kernel)

def r263 : Cut := fromMask Box0.m263 [-5, -3, -1, 1, 2, 2, -2, -2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 1, -2, -2, -1, 1, 3, 5]
  4005 (by decide +kernel) (by decide +kernel)

def r264 : Cut := fromMask Box0.m264 [-3, -1, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, -1, -1, 0, 2]
  66 (by decide +kernel) (by decide +kernel)

def r265 : Cut := fromMask Box0.m265 [-4, -2, 0, 2, 3, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, -3, -1, 0, 2, 4]
  1891 (by decide +kernel) (by decide +kernel)

def r266 : Cut := fromMask Box0.m266 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, -1, -1, 1, 0, 0, 0, 0, 0, 1, -2, -2, -1, 0, 1, 2, 2, 4, 6, 7, 9]
  17205 (by decide +kernel) (by decide +kernel)

def r267 : Cut := fromMask Box0.m267 [-4, -2, 0, 2, 3, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 1, -3, -2, 0, 2, 4]
  1770 (by decide +kernel) (by decide +kernel)

def r268 : Cut := fromMask Box0.m268 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 1, -1, -2, -1, 0, 1, 2, 2, 4, 6, 7, 9]
  17391 (by decide +kernel) (by decide +kernel)

def r269 : Cut := fromMask Box0.m269 [-5, -3, -1, 1, 2, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, -2, -2, 0, 1, 3, 5]
  3916 (by decide +kernel) (by decide +kernel)

def r270 : Cut := fromMask Box0.m270 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -2, -1, 0, 0, 2, 3, 5, 7]
  9591 (by decide +kernel) (by decide +kernel)

def r271 : Cut := fromMask Box0.m271 [-6, -4, -2, 0, 1, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 1, 2, -2, 0, -1, 0, 2, 4, 6]
  6555 (by decide +kernel) (by decide +kernel)

def r272 : Cut := fromMask Box0.m272 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, -1, 0, 1, 2, 2, 3, 4, 6, 8]
  16110 (by decide +kernel) (by decide +kernel)

def r273 : Cut := fromMask Box0.m273 [-6, -4, -3, -1, 0, 0, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 1, 3, 4, 6]
  8911 (by decide +kernel) (by decide +kernel)

def r274 : Cut := fromMask Box0.m274 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 0, 1, 2, 2, 3, 4, 6, 8]
  16290 (by decide +kernel) (by decide +kernel)

def r275 : Cut := fromMask Box0.m275 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 0, 1, 1, 3, 5, 7]
  9591 (by decide +kernel) (by decide +kernel)

def r276 : Cut := fromMask Box0.m276 [-10, -8, -6, -4, -3, -2, -2, -1, 0, 1, 3, 0, 0, -1, 0, 0, 0, 1, 0, -3, -2, 0, 1, 2, 3, 3, 4, 6, 8, 10]
  20503 (by decide +kernel) (by decide +kernel)

def r277 : Cut := fromMask Box0.m277 [-4, -2, 0, 2, 3, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -3, -1, 0, 2, 4]
  1830 (by decide +kernel) (by decide +kernel)

def r278 : Cut := fromMask Box0.m278 [-8, -6, -5, -3, -2, -2, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  16290 (by decide +kernel) (by decide +kernel)

def r279 : Cut := fromMask Box0.m279 [-8, -6, -4, -3, -2, -1, -1, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -3, -1, 0, 1, 1, 2, 3, 5, 7, 9]
  15400 (by decide +kernel) (by decide +kernel)

def r280 : Cut := fromMask Box0.m280 [-8, -6, -4, -2, -2, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -2, -1, 0, 1, 1, 3, 5, 6, 8]
  13530 (by decide +kernel) (by decide +kernel)

def r281 : Cut := fromMask Box0.m281 [-8, -6, -5, -3, -2, -2, -1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  16471 (by decide +kernel) (by decide +kernel)

def r282 : Cut := fromMask Box0.m282 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  17020 (by decide +kernel) (by decide +kernel)

def r283 : Cut := fromMask Box0.m283 [-8, -6, -4, -2, -1, -1, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 1, 1, 2, 3, 5, 7]
  12561 (by decide +kernel) (by decide +kernel)

def r284 : Cut := fromMask Box0.m284 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  16653 (by decide +kernel) (by decide +kernel)

def r285 : Cut := fromMask Box0.m285 [-10, -8, -6, -4, -3, -2, -2, -1, 0, 2, 3, 0, 0, -1, 0, 0, 1, 0, 0, -1, -2, 0, 1, 2, 2, 3, 4, 6, 7, 9]
  19701 (by decide +kernel) (by decide +kernel)

def r286 : Cut := fromMask Box0.m286 [-5, -3, -1, 1, 2, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -3, -2, -1, 1, 3, 5]
  3655 (by decide +kernel) (by decide +kernel)

def r287 : Cut := fromMask Box0.m287 [-5, -3, -1, 1, 2, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 1, 1, -2, -2, -1, 1, 3, 5]
  3828 (by decide +kernel) (by decide +kernel)

def r288 : Cut := fromMask Box0.m288 [-4, -2, 0, 1, 3, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 1, 1, -3, -2, 0, 2, 4]
  1830 (by decide +kernel) (by decide +kernel)

def r289 : Cut := fromMask Box0.m289 [-5, -3, -1, 1, 2, 2, -1, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 1, 1, -2, -2, -1, 1, 3, 5]
  3916 (by decide +kernel) (by decide +kernel)

def r290 : Cut := fromMask Box0.m290 [-6, -4, -2, 0, 1, 1, 1, -2, -1, 0, 0, 1, 1, 0, 0, 0, -1, 0, -1, 0, 0, 2, 1, -1, -1, -1, 0, 2, 4, 6]
  6786 (by decide +kernel) (by decide +kernel)

def r291 : Cut := fromMask Box0.m291 [-8, -6, -4, -2, -1, -1, 0, 1, 2, -1, -1, 0, 1, 1, 0, 0, 0, 0, -1, 0, 1, 1, -1, 0, 1, 1, 2, 3, 5, 7]
  12246 (by decide +kernel) (by decide +kernel)

def r292 : Cut := fromMask Box0.m292 [-4, -2, 0, 2, 3, 0, 0, -1, -1, 0, 1, 1, -1, -1, 0, 0, 1, 1, -1, -1, 0, 0, 1, 1, 0, -3, -2, 0, 2, 4]
  1378 (by decide +kernel) (by decide +kernel)

def r293 : Cut := fromMask Box0.m293 [-10, -8, -6, -4, -3, -2, -2, -1, 0, 2, 3, 0, -1, 0, 0, 0, 0, 0, 0, -3, -1, -1, 1, 2, 3, 3, 4, 6, 8, 10]
  20301 (by decide +kernel) (by decide +kernel)

def r294 : Cut := fromMask Box0.m294 [-5, -3, -1, 1, 2, 2, -2, -2, -1, 0, 1, 1, 1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 2, 1, -2, -2, 0, 1, 3, 5]
  4278 (by decide +kernel) (by decide +kernel)

def r295 : Cut := fromMask Box0.m295 [-10, -8, -6, -4, -3, -2, -2, -1, 0, 2, 3, 0, -1, 0, 0, 0, 1, 0, 0, -3, -1, -1, 1, 2, 2, 3, 4, 6, 8, 10]
  20100 (by decide +kernel) (by decide +kernel)

def r296 : Cut := fromMask Box0.m296 [-4, -2, 0, 2, 3, 0, 0, -1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 1, 1, 0, -3, -2, 0, 2, 4]
  1081 (by decide +kernel) (by decide +kernel)

def r297 : Cut := fromMask Box0.m297 [-7, -5, -3, -2, -1, -1, 0, 1, -1, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1, 0, 1, -3, -1, 0, 1, 1, 2, 4, 6, 8]
  11628 (by decide +kernel) (by decide +kernel)

def r298 : Cut := fromMask Box0.m298 [-4, -2, 0, 2, 3, -1, -1, -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, -3, -1, 0, 2, 4]
  2016 (by decide +kernel) (by decide +kernel)

def r299 : Cut := fromMask Box0.m299 [-7, -5, -3, -1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 1, 2, 4, 6]
  9045 (by decide +kernel) (by decide +kernel)

def r300 : Cut := fromMask Box0.m300 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, -1, -1, 1, 0, 0, 0, 0, 0, 1, 0, -2, -1, 0, 1, 2, 2, 3, 5, 7, 9]
  16836 (by decide +kernel) (by decide +kernel)

def r301 : Cut := fromMask Box0.m301 [-4, -2, 0, 2, 3, 0, -1, -2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -3, -1, 0, 2, 4]
  1830 (by decide +kernel) (by decide +kernel)

def r302 : Cut := fromMask Box0.m302 [-6, -4, -2, 0, 1, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -2, -1, -1, 1, 2, 4, 6]
  6441 (by decide +kernel) (by decide +kernel)

def r303 : Cut := fromMask Box0.m303 [-5, -3, -1, 1, 2, 2, -1, -2, -1, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 2, 2, -2, -2, -1, 1, 3, 5]
  4095 (by decide +kernel) (by decide +kernel)

def r304 : Cut := fromMask Box0.m304 [-10, -8, -6, -4, -3, -3, -2, -1, 0, 1, 3, 0, -1, 0, 0, 0, 0, 1, 0, -1, -1, 0, 1, 2, 3, 3, 4, 6, 7, 9]
  20503 (by decide +kernel) (by decide +kernel)

def r305 : Cut := fromMask Box0.m305 [-5, -3, -1, 1, 2, 2, -1, -2, -1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 2, -2, -2, -1, 1, 3, 5]
  4005 (by decide +kernel) (by decide +kernel)

def r306 : Cut := fromMask Box0.m306 [-6, -4, -2, 0, 1, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 2, -1, -1, 0, 1, 3, 5]
  6105 (by decide +kernel) (by decide +kernel)

def r307 : Cut := fromMask Box0.m307 [-5, -3, -1, 1, 2, 2, -1, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 2, -2, -2, -1, 1, 3, 5]
  3916 (by decide +kernel) (by decide +kernel)

def r308 : Cut := fromMask Box0.m308 [-5, -3, -2, 0, 1, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -1, -1, 0, 2, 4, 6]
  6105 (by decide +kernel) (by decide +kernel)

def r309 : Cut := fromMask Box0.m309 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0, -1, 0, -1, -2, -1, 0, 1, 2, 2, 4, 5, 7, 9]
  16653 (by decide +kernel) (by decide +kernel)

def r310 : Cut := fromMask Box0.m310 [-9, -7, -5, -3, -2, -1, -1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 2, 2, 3, 5, 6, 8]
  15931 (by decide +kernel) (by decide +kernel)

def r311 : Cut := fromMask Box0.m311 [-9, -7, -5, -3, -2, -1, -1, 0, 1, 2, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, -1, -1, 0, 1, 2, 2, 3, 5, 6, 8]
  15753 (by decide +kernel) (by decide +kernel)

def r312 : Cut := fromMask Box0.m312 [-6, -4, -2, 0, 1, 1, 2, -2, -2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1, 0, 1, 1, -2, 0, -1, 0, 2, 4, 6]
  6670 (by decide +kernel) (by decide +kernel)

def r313 : Cut := fromMask Box0.m313 [-6, -4, -2, 0, 1, 1, 1, -2, -2, 0, 0, 1, 1, 1, 0, 0, 0, 0, -1, -1, 0, 1, 1, -1, 0, -1, 0, 2, 4, 6]
  6903 (by decide +kernel) (by decide +kernel)

def r314 : Cut := fromMask Box0.m314 [-6, -4, -2, 0, 1, 1, 1, -2, -2, 0, 0, 1, 1, 1, 0, 0, 0, -1, -1, -1, 0, 1, 2, -1, 0, -1, 0, 2, 4, 6]
  7021 (by decide +kernel) (by decide +kernel)

def r315 : Cut := fromMask Box0.m315 [-5, -3, -1, 1, 2, 3, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -2, -1, 1, 2, 4]
  3486 (by decide +kernel) (by decide +kernel)

def r316 : Cut := fromMask Box0.m316 [-10, -8, -6, -4, -3, -2, -2, -1, 0, 1, 3, 0, 0, -1, 0, 0, 0, 1, 0, -2, -2, 0, 1, 2, 3, 3, 4, 6, 8, 9]
  20301 (by decide +kernel) (by decide +kernel)

def r317 : Cut := fromMask Box0.m317 [-7, -5, -3, -2, -1, -1, 0, 1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, 0, 1, 1, -2, -1, 0, 0, 1, 2, 4, 6, 8]
  11935 (by decide +kernel) (by decide +kernel)

def r318 : Cut := fromMask Box0.m318 [-4, -2, 0, 2, 3, -1, -1, -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -4, -3, -1, 1, 3, 5]
  2080 (by decide +kernel) (by decide +kernel)

def r319 : Cut := fromMask Box0.m319 [-7, -5, -4, -2, -2, -1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -2, -1, 0, 1, 1, 3, 4, 6, 8]
  13041 (by decide +kernel) (by decide +kernel)

def r320 : Cut := fromMask Box0.m320 [-9, -7, -5, -3, -2, -2, -1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 1, 1, 2, 4, 5, 7, 9]
  16653 (by decide +kernel) (by decide +kernel)

def r321 : Cut := fromMask Box0.m321 [-9, -7, -5, -4, -2, -2, -1, 0, 1, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 1, 2, 3, 3, 5, 7, 8]
  17205 (by decide +kernel) (by decide +kernel)

def r322 : Cut := fromMask Box0.m322 [-4, -2, 0, 2, 4, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 1, 3]
  741 (by decide +kernel) (by decide +kernel)

def r323 : Cut := fromMask Box0.m323 [-10, -8, -6, -4, -3, -3, -2, -1, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, 1, -2, -1, 0, 1, 2, 3, 4, 4, 6, 8, 10]
  21528 (by decide +kernel) (by decide +kernel)

def r324 : Cut := fromMask Box0.m324 [-7, -5, -3, -1, 1, 0, 1, 2, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 1, 3, 4, 6]
  9045 (by decide +kernel) (by decide +kernel)

def r325 : Cut := fromMask Box0.m325 [-6, -4, -2, 0, 1, 1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 0, 0, 2, 4, 6]
  6441 (by decide +kernel) (by decide +kernel)

def r326 : Cut := fromMask Box0.m326 [-5, -3, -1, 1, 2, 2, -2, -2, -1, 0, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 0, 1, 1, 2, -2, -1, -1, 1, 3, 5]
  4371 (by decide +kernel) (by decide +kernel)

def r327 : Cut := fromMask Box0.m327 [-10, -8, -6, -4, -3, -3, -2, -1, 0, 1, 2, 0, -1, 0, 0, 0, 0, 0, 1, -3, -1, 0, 1, 2, 3, 4, 4, 6, 8, 10]
  21321 (by decide +kernel) (by decide +kernel)

def r328 : Cut := fromMask Box0.m328 [-6, -4, -2, 0, 1, 1, 2, -2, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 0, 0, 2, 4, 6]
  6555 (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.GolombThirty.FastDual
