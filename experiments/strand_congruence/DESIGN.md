# A local test of one scale change

I wrote this protocol after reading the two failures and the baseline contribution table, before evaluating the altered strand. This is a discovery panel, with no claim of independent validation.

I hold the checkpoint, projection seeds, all seven logical IDs, registry order, two token blocks and the external blend fixed. I alter only a private copy of ID 105. At site 451 the most adverse group in this addition is group 488, feature 40 and columns 256 through 287. Its f32 scale starts at byte offset 12912. Feature 40 is inactive at site 83. Halve that scale exactly, with the existing native scale tool using arguments `1 40 8`. Recompute the two wire checksums. The identity edit `0 40 8` must reproduce the source. Halving the same columns of adjacent feature 41 is the comparison. That feature is inactive at 451. It should leave the failure there intact.

Report both margins for masks 20 and 84. Check whether 4 to 20 remains a strict gain while 68 to 84 stops losing the correct prediction at 451. Then compare all 128 masks, all 512 positions and every proper subset extension against the original. Count individual losses as well as gains. Check whether 4 to 20 retains every previously correct prediction under every common continuation. Report any other newly fragile extensions. Reuse results only for masks without 105. Compare replay and direct model digests on all altered cases.

No optimizer updates, live routing, production strand changes or sealed data enter this test.
