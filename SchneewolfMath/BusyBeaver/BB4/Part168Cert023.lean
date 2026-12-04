import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1533M : Machine 4 := unpackMachine4 712693537
noncomputable def c1533tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aa2807ab9c55543d5e251d550f578942a8a01eae700004b3218000000000600a74800018000011cc86000550f57894
noncomputable def c1533tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aeab332ca8000acccb2a0aaab332ca8aaaacccb2a2aaaeaf1ca8aaababb32a0002eaf1ca82aababc72a2aeaeaf1ca8
noncomputable def c1533tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733075131560) c1533tlll c1533tllr
noncomputable def c1533tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aaac732cb8aaab2ccb2a2aeacb32ca82aab1ccb2e0002cb32ca82aab1ccb2a2aaac732ca8abab1ccb2a0aaacb32ca8
noncomputable def c1533tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x514e000f4940005e39915000199664540000003281aaab2ccb2e0055000028175540000a040006643281
noncomputable def c1533tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733041863864) c1533tlrl c1533tlrr
noncomputable def c1533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745745576) c1533tll c1533tlr
noncomputable def c1533trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15555d9995501559966b255556659ac9015576665540555e39ac955543d5d9140555d99ac955557666b255555e39ac9
noncomputable def c1533trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15570003ae955559966555d556659955555d99665555575e39955015578e65555555e39955755578e65540556659955
noncomputable def c1533trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015779985749) c1533trll c1533trlr
noncomputable def c1533trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aaaeaec566000b2cc943aaaa807a75e2aababb1598002b33250eaa8a0000e08002800050eabaa0001438002c73250e
noncomputable def c1533trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x514e000120caaacb32566aaab2cc9598aaac732566aaababc5598aaab332566aaaaccc959aaaac732566
noncomputable def c1533trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733075150182) c1533trrl c1533trrr
noncomputable def c1533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529858) c1533trl c1533trr
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465942112945) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xf59966f1cdd991eaf2cca3993332d5e3abb00018000), (unpackWindows 12 3 5 0xabab5554aaaaaae7554aaa805528a7aa8a55140028000), c1533t⟩
theorem c1533tlll_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tlll.values = true := by
  decide +kernel
theorem c1533tllr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tllr.values = true := by
  decide +kernel
theorem c1533tll_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733075131560) c1533tlll c1533tllr (by decide +kernel) c1533tlll_closed c1533tllr_closed
theorem c1533tlrl_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tlrl.values = true := by
  decide +kernel
theorem c1533tlrr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tlrr.values = true := by
  decide +kernel
theorem c1533tlr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733041863864) c1533tlrl c1533tlrr (by decide +kernel) c1533tlrl_closed c1533tlrr_closed
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745745576) c1533tll c1533tlr (by decide +kernel) c1533tll_closed c1533tlr_closed
theorem c1533trll_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533trll.values = true := by
  decide +kernel
theorem c1533trlr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533trlr.values = true := by
  decide +kernel
theorem c1533trl_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015779985749) c1533trll c1533trlr (by decide +kernel) c1533trll_closed c1533trlr_closed
theorem c1533trrl_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533trrl.values = true := by
  decide +kernel
theorem c1533trrr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533trrr.values = true := by
  decide +kernel
theorem c1533trr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733075150182) c1533trrl c1533trrr (by decide +kernel) c1533trrl_closed c1533trrr_closed
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529858) c1533trl c1533trr (by decide +kernel) c1533trl_closed c1533trr_closed
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465942112945) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 712693557
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c7333c300c400f10ccc33330000c3f03000cc0333c
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cf300e0cc3b330e333373032333c4f0cd03334300e
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0xfcc3300), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 712701217
noncomputable def c1535tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbc6787bdf82f19bdef7e02c6787bdf82f198def7e0bc6601bdf80b198def7e02c66f7bdf82f1980037e02c6787e1f40b1980037e02c6637e1f40000000018029d20000600b1980787d02c66f7e1f40b19806f7e0
noncomputable def c1535tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5b8df8a45000b8a32ea40028df8a452a8a01e28740550f146150000fc518554538003c2500018a30a04000000328100014630a06f19bf0f7e0bc663c3df80b19bf0f7e001540000a04000628c615
noncomputable def c1535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762775140320) c1535tll c1535tlr
noncomputable def c1535trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800050e000afc51974aa2800038201623c3f134058e1efc4d2de387bf134058bf0fc4d0162f7bf1340588defc4d2de237bf134058806fc4d016ef7e2914002e1f8a452de201bf134b78bdefc4d
noncomputable def c1535trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb78e1f89d32de2f7e274c058e1f89d32de237e274cb7880789d3016237e274c058bdf89d30162fc526cd453800048301623c526cc002bf148b2000a3c522c805b8f148b2016efc522c805880789d3
noncomputable def c1535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774424754) c1535trl c1535trr
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736070213) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x187e1efc0df800f0fc5078a3f0f1e1f87bdef78def00df8a300018000), (unpackWindows 8 3 5 0x16e5bc405880aa514e55140028000), c1535t⟩
theorem c1535tll_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tll.values = true := by
  decide +kernel
theorem c1535tlr_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tlr.values = true := by
  decide +kernel
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762775140320) c1535tll c1535tlr (by decide +kernel) c1535tll_closed c1535tlr_closed
theorem c1535trl_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535trl.values = true := by
  decide +kernel
theorem c1535trr_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535trr.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774424754) c1535trl c1535trr (by decide +kernel) c1535trl_closed c1535trr_closed
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736070213) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 712709217
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc3bc33cc38c0e0c38f0ef3370f1333703100c3c3003c4c32
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 1992717217
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc700d0fc73f13fc703103c40f000c3c30c3c30f1
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc330c3f30f333bccef334c323038c33
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 3272717217
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3cc0ef0cf30ff3370f1333703100c3c3003c4c32
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 4552717217
noncomputable def c1539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccdc0c80f100c3c30c0c70f1
noncomputable def c1539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3fc33c3c8c0e30ccc0f
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1539t⟩
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tl.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tr.values = true := by
  decide +kernel
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 10952717217
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33032003c700f13c3340331000c3f030300c70331
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f3c0ccf00f0cc3f0c0e0c03b300e03038cc0e
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30ccc00), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 16072717217
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cf1f3c40f100c3c30c0c70f1
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3330c8c0ef03833f
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 17352717217
noncomputable def c1542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c80f100c3c30c0c70f1
noncomputable def c1542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3ff3c8c0ef0cc33f
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1542t⟩
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tl.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tr.values = true := by
  decide +kernel
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 22472717217
noncomputable def c1543tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c033f0fc3c03cf03f3c0ff300c3c3f030000c0f0303ccc0f0f0
noncomputable def c1543tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf1cf3c40cf1333c7ccf1003c4c0f10ffc0fff0300c7c0f1
noncomputable def c1543tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1543tlll c1543tllr
noncomputable def c1543tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc334c30d33c34c0cd33fc7cff1ff3c4c3f1f0fc4c00d
noncomputable def c1543tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd0cf34fccdff33403cdf33343ccdfc3340ccd333373ccd
noncomputable def c1543tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1543tlrl c1543tlrr
noncomputable def c1543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1543tll c1543tlr
noncomputable def c1543trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc38f30e0c03b300e0cc383fcdcff340fcd3cf37f3cd33f373032
noncomputable def c1543trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330333c0cf33cecff383033ffc3b30ce0fc3b3f0e3fc3b3cce
noncomputable def c1543trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c1543trll c1543trlr
noncomputable def c1543trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfc0f330fccf3f33cccccf333cf0cc03330cccff333
noncomputable def c1543trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcffcf3f0fcff3f3ffccfc0f3f0ccff333f3ccfccf3f
noncomputable def c1543trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246591) c1543trrl c1543trrr
noncomputable def c1543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c1543trl c1543trr
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c1543t⟩
theorem c1543tlll_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tlll.values = true := by
  decide +kernel
theorem c1543tllr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tllr.values = true := by
  decide +kernel
theorem c1543tll_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1543tlll c1543tllr (by decide +kernel) c1543tlll_closed c1543tllr_closed
theorem c1543tlrl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tlrl.values = true := by
  decide +kernel
theorem c1543tlrr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tlrr.values = true := by
  decide +kernel
theorem c1543tlr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1543tlrl c1543tlrr (by decide +kernel) c1543tlrl_closed c1543tlrr_closed
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1543tll c1543tlr (by decide +kernel) c1543tll_closed c1543tlr_closed
theorem c1543trll_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trll.values = true := by
  decide +kernel
theorem c1543trlr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trlr.values = true := by
  decide +kernel
theorem c1543trl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c1543trll c1543trlr (by decide +kernel) c1543trll_closed c1543trlr_closed
theorem c1543trrl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trrl.values = true := by
  decide +kernel
theorem c1543trrr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trrr.values = true := by
  decide +kernel
theorem c1543trr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246591) c1543trrl c1543trrr (by decide +kernel) c1543trrl_closed c1543trrr_closed
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c1543trl c1543trr (by decide +kernel) c1543trl_closed c1543trr_closed
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 712733537
noncomputable def c1544tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c1544tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff303103c73fc33f3cfc0ff0ffc
noncomputable def c1544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1544tll c1544tlr
noncomputable def c1544trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f703dcfc4ff1ffc40fd
noncomputable def c1544trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f338fceff38c0e3ff7ffd30c8cce
noncomputable def c1544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1544trl c1544trr
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1544t⟩
theorem c1544tll_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tll.values = true := by
  decide +kernel
theorem c1544tlr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tlr.values = true := by
  decide +kernel
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1544tll c1544tlr (by decide +kernel) c1544tll_closed c1544tlr_closed
theorem c1544trl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544trl.values = true := by
  decide +kernel
theorem c1544trr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544trr.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1544trl c1544trr (by decide +kernel) c1544trl_closed c1544trr_closed
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 712773237
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f303cccf300cc00c3c3000330cc
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc323038cfdc0c40f1c3c7cfd
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 712773257
noncomputable def c1546tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c3c3033c03f0
noncomputable def c1546tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7031cf30fccff300f1
noncomputable def c1546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1546tll c1546tlr
noncomputable def c1546trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fdffc703d03f4cfd
noncomputable def c1546trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38ccefff4c32303bcce
noncomputable def c1546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1546trl c1546trr
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1546t⟩
theorem c1546tll_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tll.values = true := by
  decide +kernel
theorem c1546tlr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tlr.values = true := by
  decide +kernel
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1546tll c1546tlr (by decide +kernel) c1546tll_closed c1546tlr_closed
theorem c1546trl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546trl.values = true := by
  decide +kernel
theorem c1546trr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546trr.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1546trl c1546trr (by decide +kernel) c1546trl_closed c1546trr_closed
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 712773277
noncomputable def c1547tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c1547tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c40f1cf30fccff330f1
noncomputable def c1547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1547tll c1547tlr
noncomputable def c1547trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb3fd3ff7ffd33f7cfdc0f40fdc3f43fd
noncomputable def c1547trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cf38fceff3bcce033b0ce33383ce
noncomputable def c1547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1547trl c1547trr
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1547t⟩
theorem c1547tll_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tll.values = true := by
  decide +kernel
theorem c1547tlr_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tlr.values = true := by
  decide +kernel
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1547tll c1547tlr (by decide +kernel) c1547tll_closed c1547tlr_closed
theorem c1547trl_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547trl.values = true := by
  decide +kernel
theorem c1547trr_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547trr.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1547trl c1547trr (by decide +kernel) c1547trl_closed c1547trr_closed
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 712773337
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5500002810000000ca04002de4caa8000acac6aa0002c6b1aa800011abc6000550ef261400000000600a7480001800000cabc600aa2807791c
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x514e000120c002800050e000acabd438002c6af50e015526562f405556358bd00012655e540005635795514e000ee94aa28000382
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1deb1ac9951de51ac5958c6af655f79300018000), (unpackWindows 5 3 5 0xaa514e55140028000), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 712773357
noncomputable def c1549tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc03cf0cf3c330f0000c3f0300c3c00cf0
noncomputable def c1549tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4c031003c433cc03fc03ff0cffc333cc
noncomputable def c1549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1549tll c1549tlr
noncomputable def c1549trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff4ccfd00ff4c0fd300f40f3d33cf4f0fd
noncomputable def c1549trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cc33ce0ff3830ce33ff730320c0383cce
noncomputable def c1549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1549trl c1549trr
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 5 3 2 0xfcc3300), c1549t⟩
theorem c1549tll_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tll.values = true := by
  decide +kernel
theorem c1549tlr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tlr.values = true := by
  decide +kernel
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1549tll c1549tlr (by decide +kernel) c1549tll_closed c1549tlr_closed
theorem c1549trl_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549trl.values = true := by
  decide +kernel
theorem c1549trr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549trr.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1549trl c1549trr (by decide +kernel) c1549trl_closed c1549trr_closed
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 712773377
noncomputable def c1550tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333ccffc3c0cf3303f0cfc0cf000c3c30f3c0ff0
noncomputable def c1550tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f4ff1ffc703dc3c43f1ff3303103c73f1
noncomputable def c1550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1550tll c1550tlr
noncomputable def c1550trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03830e3ccbf323038c320cc8ffd0ff73fdfff7332
noncomputable def c1550trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf3f338fce3c3bf0e333bfce
noncomputable def c1550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1550trl c1550trr
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1550t⟩
theorem c1550tll_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tll.values = true := by
  decide +kernel
theorem c1550tlr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tlr.values = true := by
  decide +kernel
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1550tll c1550tlr (by decide +kernel) c1550tll_closed c1550tlr_closed
theorem c1550trl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trl.values = true := by
  decide +kernel
theorem c1550trr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trr.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1550trl c1550trr (by decide +kernel) c1550trl_closed c1550trr_closed
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 712773437
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff0cfc00c3c30f0f3cfc
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc323038cfdc0c40f1c3c7cfd
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 712773457
noncomputable def c1552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc33f3f70f133f4c32c0c4ffcfff03fc00c3c30cff00f1
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1552t⟩
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  decide +kernel
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 712773477
noncomputable def c1553tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c3c3033c03f0
noncomputable def c1553tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7031cff0ffcfff00f1
noncomputable def c1553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1553tll c1553tlr
noncomputable def c1553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fd33f7ff1c0f70fdf3f7ffd
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1553t⟩
theorem c1553tll_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tll.values = true := by
  decide +kernel
theorem c1553tlr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tlr.values = true := by
  decide +kernel
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1553tll c1553tlr (by decide +kernel) c1553tll_closed c1553tlr_closed
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tr.values = true := by
  decide +kernel
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 712773537
noncomputable def c1554tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c3c3033c03f0
noncomputable def c1554tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7031cff0ffcfff00f1
noncomputable def c1554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1554tll c1554tlr
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fd33f7ff1c0f70fdf3f7ffd
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1554t⟩
theorem c1554tll_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tll.values = true := by
  decide +kernel
theorem c1554tlr_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tlr.values = true := by
  decide +kernel
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1554tll c1554tlr (by decide +kernel) c1554tll_closed c1554tlr_closed
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 712773557
noncomputable def c1555tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c3c3033c03f0
noncomputable def c1555tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7031cff0ffcfff00f1
noncomputable def c1555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1555tll c1555tlr
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fd33f7ff1c0f70fdf3f7ffd
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1555t⟩
theorem c1555tll_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tll.values = true := by
  decide +kernel
theorem c1555tlr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tlr.values = true := by
  decide +kernel
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1555tll c1555tlr (by decide +kernel) c1555tll_closed c1555tlr_closed
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 712781217
noncomputable def c1556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303dc3f4ff10fc73f1ffc70f133c703100c3c3003c7cf1
noncomputable def c1556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef0cfccef038cce3f3bffd30cb3fdf3f43fd3ff4c0e
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1556t⟩
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tl.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tr.values = true := by
  decide +kernel
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 3272789217
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbcfdc3f4cfd30cb0f1c0f703100c3c3003c40fd
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfff3bc33f03c3cecf3bff2cfc8ff23038fce
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 4552789217
noncomputable def c1558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83f2c3f4cfdf3f40f1c3c403100c3c30c0c40fd
noncomputable def c1558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cfceff3bc3330383ce3fcbff2c03b3ce
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1558t⟩
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tl.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tr.values = true := by
  decide +kernel
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 5832789217
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83f2c3f4cfdf3f40f1c3c7c3000c0c30c0c40fd
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00cfc33c03f3ce3f38c0e3fcbff20f3bfce
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 10952789217
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fc8c3233f7cfd0fcb0f103f703100c3c3003c70fd
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3f3bfcef0cff0e0f3b30e303830e3c3b3ce
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 16072789217
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf230cbc3233f40fdc3f7cfdc0f40f1c3c703100c3c30f0c7c3d
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccffff3b3ce3f3bc33f338c0e3338ff20fcb3f2ffc83ce
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 17352789217
noncomputable def c1562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320fcb0fd33f7cfd03c70f100c3c30c0c40fd
noncomputable def c1562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcfceff3bc33f0383ce3fcbff2303b3ce
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1562t⟩
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tl.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tr.values = true := by
  decide +kernel
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 18632789217
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320fcb0fd33f7cfd03c70f100c3c30c0c40fd
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fffcef0cfc3f0f3b3ce3fcbff23038fce
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1563t⟩
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  decide +kernel
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 16072797217
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffcc0ef0cf3fff3f70f133f703100c3c3003c4c32
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 18632797217
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40f100c3c30c0c70f1
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 1032677257
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4ccc00c00f0c3c3ccc
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33333bcce00ccc323fc7ff1c034c0e
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 1032693257
noncomputable def c1567tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf1cc330c031003c43330cccc33030000c0303000cc030cc
noncomputable def c1567tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330e3c0cc300ecc038330e03334cccd3003400cd303373032
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1567t⟩
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tl.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tr.values = true := by
  decide +kernel
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 1032717257
noncomputable def c1568tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb8c36aa000063177142a8a0026470055030d71400000000600000560918000018c346000004317714
noncomputable def c1568tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1540c630d405536b0c252a9c00630d400061b58150000000ca0400041232810001868ca054590000c25
noncomputable def c1568tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c1568tll c1568tlr
noncomputable def c1568trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb5825438aa28000382000a00014380074318c5d01558c630d40075618c5d001c0c631740076318c5d
noncomputable def c1568trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a8a0061b2c00043186bb00018c61aec002e318bab514e000120c00036b0483000b5862eac05503186bb
noncomputable def c1568tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774952206) c1568trl c1568trr
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22887369781) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x318c43180631586000c61b56d618c36b048000), (unpackWindows 4 3 5 0x15455140028000), c1568t⟩
theorem c1568tll_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tll.values = true := by
  decide +kernel
theorem c1568tlr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tlr.values = true := by
  decide +kernel
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c1568tll c1568tlr (by decide +kernel) c1568tll_closed c1568tlr_closed
theorem c1568trl_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568trl.values = true := by
  decide +kernel
theorem c1568trr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568trr.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774952206) c1568trl c1568trr (by decide +kernel) c1568trl_closed c1568trr_closed
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22887369781) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 1032773257
noncomputable def c1569tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330ff0ffc03f000c0cf0f3c33f0
noncomputable def c1569tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c7fcc0f333cc3f33031
noncomputable def c1569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1569tll c1569tlr
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fd03f4ff1ffc703dc3f7ffd
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1569t⟩
theorem c1569tll_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tll.values = true := by
  decide +kernel
theorem c1569tlr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tlr.values = true := by
  decide +kernel
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1569tll c1569tlr (by decide +kernel) c1569tll_closed c1569tlr_closed
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 1032797257
noncomputable def c1570tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcccc33003cc30f333ff0000c00ff00ffc030cc
noncomputable def c1570tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303fdc03f4c0fd00ff4c03d300c400f103fc400fd
noncomputable def c1570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c1570tll c1570tlr
noncomputable def c1570trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f30cf383fce3c0cf303203ff70ffd33ff4300e
noncomputable def c1570trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcccff30ffcf33f300fccc3f30cfcc0ff3
noncomputable def c1570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c1570trl c1570trr
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1570t⟩
theorem c1570tll_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570tll.values = true := by
  decide +kernel
theorem c1570tlr_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570tlr.values = true := by
  decide +kernel
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c1570tll c1570tlr (by decide +kernel) c1570tll_closed c1570tlr_closed
theorem c1570trl_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570trl.values = true := by
  decide +kernel
theorem c1570trr_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570trr.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c1570trl c1570trr (by decide +kernel) c1570trl_closed c1570trr_closed
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 1032653337
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3281002d3d515d005600002810001aa2b360ac7a673d442b1f39cf51000b2754574015939ea8f0002cf54eb0015899ea8f0ac28009d1c00000000600056013aa14000a9d53ac0ac78133d44
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x63e299ce7ad8f8ce739eb63e200267ac002ea8a666614e000120d8f881339eb2b1e99ea348002800060e2b1e04ea3480564f547a90001aa76c5405627547a92b0a0000e08ac7ce7a8d2
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85299841) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x139e933d013a9ea89d52739a6730267aa280048000), (unpackWindows 5 3 5 0x158f015856140028000), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85299841) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 1032709337
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xada1991500000cd6c3281000004da19915000ac000002810158f4da15b6c0158fada15b6c000000000328100005856d0cb000000b4335b1c00005026d0cb0000ac00136814000000000018000000866b61800158500009b1c000acb42b683c
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x7ada19acb2b1fb856d0aab000074da19acb2b0a7000004830158f4da0adf20158fada0adf22b1fb026d0aab0158f4da19e56000050000060e00005866b660e01585000003822b1fc026d05652b1fc856d056500000b43323820158fada19e56
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 741757638617) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0xada194da19866b6b42b600136b4335ada154da15856d0026d00000900000), (unpackWindows 5 4 5 0x158f000ac015850000500000), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 3) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 3) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 3) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 741757638617) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 1032733337
noncomputable def c1573tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e9d515d000bcf545742b1e9d4f510ac7cf53d440001aa2b170002a754eb0000b3d53ac0056013aa140000000060000051581802b0a00274700566a7aa3c
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x63e204ea74d8f8ea7a9d32b1e9d522a8ac7cf548aa614e000120cac28000382000a00018380006a9db950000000ca040002b032810159aa29f84002d15860e
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085449857) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x353d013aa2b13d513aa4f534ea7aa280048000), (unpackWindows 5 3 5 0x158f015856140028000), c1573t⟩
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tl.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085449857) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 1032773337
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca04002b2b1aa8000b1ac6aa00550000281015404c9850aa2800991c0000000060000032af18000011abc600002a64caa8
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14538000483000a0001438002b2af50e000b1abd43805556358bd00012655e540005635795015526562f4aa28000382
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b1ac99502651ac5958c6af655e99300048000), (unpackWindows 4 3 5 0x15455140028000), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 1032797337
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x65d78950001970ca0400051d78950000000ca04055467973401540000a040004523281000a9a3aea000047797142a8a00268700006f2e180000000006000005e29180015404d1c50002cf2eba8
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaa6de33cf30000ebc520c002de3bcab2a9b78ef998002ef2e50e2a9b78cf9994538000483000b78a5438aa28000382000a00014394de3af19cd015519e5ae405547796b95378ebc67b4002cf2e50e
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22878821797) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2f1dc7798cf3975e8eb8134bc66ebc77974f2e4d1d78a40048000), (unpackWindows 5 3 5 0x154d015455140028000), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 2) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 2) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 2) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22878821797) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 1032653357
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333038ccecc3700d0c34c320fc40f1c3c4ccc00c00f0c0c73f1
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 1032661357
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf30d30c8c0e03c70f100c0cccc0c430d
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 1032701357
noncomputable def c1578tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000281000b36b6910002d26da44000ada4e910002a5ada4400000000600aa28009a1c016e04b6910002b5ada44
noncomputable def c1578tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a68eba90000d6d1c540004db4715000149d1c54000368e71500014738a04000368e28100013a38a040550134715
noncomputable def c1578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1578tll c1578tlr
noncomputable def c1578trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14538000483000ad6d22e8002cdb48ba000b49d22e805b81348ba2a8a0000e08002800050e000ada3a2e8002a5b48ba
noncomputable def c1578trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x58b6936d30162d6b5b4c058cdad6d3016349b5b4c058812d6d30162d6d26ec058cdb49bb2de20025b4c058a5ad6d3
noncomputable def c1578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23796074939) c1578trl c1578trr
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 710625117) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x293a4db46b6896d009a36936d1d49b66d6b5ad4b5a04b40048000), (unpackWindows 5 3 5 0xb7015455140028000), c1578t⟩
theorem c1578tll_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tll.values = true := by
  decide +kernel
theorem c1578tlr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tlr.values = true := by
  decide +kernel
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1578tll c1578tlr (by decide +kernel) c1578tll_closed c1578tlr_closed
theorem c1578trl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trl.values = true := by
  decide +kernel
theorem c1578trr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trr.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23796074939) c1578trl c1578trr (by decide +kernel) c1578trl_closed c1578trr_closed
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 710625117) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 1032733357
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef0cf3fdccf43fd30c80f1c3c4ccc00c0cf0c0c433d
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 1032741357
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc0ef03bf3dccf4f3d30cbcf1c3c4cf1c0c40303333ccc03c433d
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 1032773357
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc4c031003c430cc0ffc33ff0cc33333f0cf3c033f0033c000300c3c330f00f3c00ff0
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0cc33ce0ff3830cecc0c8300e0f3380ffd00ff4c3fd303f4c03d00cf4c33d333f4cffd
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 1032781357
noncomputable def c1582tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf13f3c7c0f1033c43cf1300c400f1000c030cccc330c0f1
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc330e3cc3bf30ecc0c8300e00cf4c33df0cf7300e
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1582t⟩
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tl.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 1032645377
noncomputable def c1583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc0e0c3b30e03c70f100c0cccc0c4c32
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1583t⟩
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  decide +kernel
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 3592645397
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3cc0ef0cc30f03c70f100c0cccc0c4c32
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 16392645397
noncomputable def c1585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffc33303bc0e0cffcf1c3c4cf1c0c40303333ccc03c4c32
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1585t⟩
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  decide +kernel
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 17672645397
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0f130cb03100c0cccf3300f1
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3ff3c8c0ef0cc33f
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 22792645397
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf13f3c7c0f1033c43cf1300c400f1000c030cccc330c0f1
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cfcf03300cfcc33f0cc38f30ecc0c8300ecc03bf30e
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 2) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 2) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 2) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 1032693437
noncomputable def c1588tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x185d8000fa466583bc2650ac28009d9ccb0a002767000053b418000000000600bbf800018000010ed06000560ef0994
noncomputable def c1588tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb0ed3ac0accabb4eb0cb32aed3ac32ccdef0eb0cb3201abac0002def0eb02b337bc3ac0002abb4eb0
noncomputable def c1588tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 742090256048) c1588tlll c1588tllr
noncomputable def c1588tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b0a01c1fb0ac98077bc0cb2601def032ccd3b4eb0cb330ed3ac0002d3b4eb02b334ed3ac18578003bc0
noncomputable def c1588tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b0a01de0f4000769da156658000f2a4000768328101580000a0599600002810000000ca040005e1da15
noncomputable def c1588tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3488184993772) c1588tlrl c1588tlrr
noncomputable def c1588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 742160813744) c1588tll c1588tlr
noncomputable def c1588trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1996769dcd1015978773459965e1dcd10159da773440560d5dcd166583bdf3040560ef784d66583bde1359960d5dcd1
noncomputable def c1588trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b0a0000e09996769da656176000e1f59965e1da65015835769959960d5da6501597876994056769da65
noncomputable def c1588trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1758252250461) c1588trll c1588trlr
noncomputable def c1588trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcb3201a99db2cc807765e2b3201a99d8002c3b460e000a000183b2cc800060e000aaed1838002d3b460e
noncomputable def c1588trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x614e000120caccd3b4676cb334ed19d8accc3b4676cb337bc19d8accabb4676cb32aed19db2ccc3b4676
noncomputable def c1588trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 742189368950) c1588trrl c1588trrr
noncomputable def c1588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3488184533890) c1588trl c1588trr
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3488185022525) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xed3b78746ae8ef700ef4ed21da2bb4bde001a80018000), (unpackWindows 9 3 5 0x30bbcb32566599600accb0a56140028000), c1588t⟩
theorem c1588tlll_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tlll.values = true := by
  decide +kernel
theorem c1588tllr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tllr.values = true := by
  decide +kernel
theorem c1588tll_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 742090256048) c1588tlll c1588tllr (by decide +kernel) c1588tlll_closed c1588tllr_closed
theorem c1588tlrl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tlrl.values = true := by
  decide +kernel
theorem c1588tlrr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tlrr.values = true := by
  decide +kernel
theorem c1588tlr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3488184993772) c1588tlrl c1588tlrr (by decide +kernel) c1588tlrl_closed c1588tlrr_closed
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 742160813744) c1588tll c1588tlr (by decide +kernel) c1588tll_closed c1588tlr_closed
theorem c1588trll_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trll.values = true := by
  decide +kernel
theorem c1588trlr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trlr.values = true := by
  decide +kernel
theorem c1588trl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1758252250461) c1588trll c1588trlr (by decide +kernel) c1588trll_closed c1588trlr_closed
theorem c1588trrl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trrl.values = true := by
  decide +kernel
theorem c1588trrr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trrr.values = true := by
  decide +kernel
theorem c1588trr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 742189368950) c1588trrl c1588trrr (by decide +kernel) c1588trrl_closed c1588trrr_closed
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3488184533890) c1588trl c1588trr (by decide +kernel) c1588trl_closed c1588trr_closed
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3488185022525) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
