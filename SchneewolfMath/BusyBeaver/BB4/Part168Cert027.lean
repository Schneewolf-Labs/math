import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1732M : Machine 4 := unpackMachine4 2569077337
noncomputable def c1732t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c038ccfdcc0cb300e303c4c031003c73330000c03330303300cfd
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1732t⟩
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732t.values = true := by
  decide +kernel
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 7689077337
noncomputable def c1733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf31003c4cc3133f30c03130cc4c0cc333303f30000c0333003030c3cc
noncomputable def c1733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0fcffc8300e0f03b30f2cf3cb3332cc0cb3c32cfccb33f2
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1733t⟩
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tl.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tr.values = true := by
  decide +kernel
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 14089077337
noncomputable def c1734t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3fc300e0ccfc33fd003c40cfdcc0c8c0cc3c033f00c0003000300ccc0f0f00c030c031
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3300), c1734t⟩
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734t.values = true := by
  decide +kernel
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 15369077337
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c4c031f00c400f1fccc0c0cc000c033303ccc3c0cc
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfff00e0ccfcf33fff3f73032033f43cfd3f3f4300e
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 16649077337
noncomputable def c1736tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4c33133cc4c03133f303fcc330c4c3cc30330cccc0fcc00030030c0333003c3033cc
noncomputable def c1736tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc3c0e0ccfcfff23cfcb3ff20c038fcf23c3cb3cf2cfccb3032cf0cb3332cc3cb33f2
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1736t⟩
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tl.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tr.values = true := by
  decide +kernel
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 20489077337
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c4cccc300c400f1cccc0c0cc000c003300ccc00ccc
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccfc330eccc38333fcc0c8300e333c40cfd333f7300e
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 2) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 2) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 2) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 21769077337
noncomputable def c1738t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f033f730320c038c031000c033303033000f1
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1738t⟩
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738t.values = true := by
  decide +kernel
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 73117337
noncomputable def c1739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1303c40ccc33330c031cccc000cc000c003300ccc0c0cc
noncomputable def c1739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3ccf0c330eccc3803c3cc0c8300e333c40cfd333f7300e
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1739t⟩
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tl.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tr.values = true := by
  decide +kernel
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 137117337
noncomputable def c1740t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c0cfdcc0c8300e300c400f1000c033303033000fd
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1740t⟩
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740t.values = true := by
  decide +kernel
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 201117337
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x35aa00f05e5d6a8001df0408a00f05e5d6a878666f40001e1999546a878666f51aa00077c1a3ec0000a0754780f0cd801580000a068fb0007814000000006000560007814000a03c32c00000003281
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x35ad4333d5302350ccf54d1ad4333d5346b4782f54c00043334030010782f54f5ad1e0bd5346b4786693b5ad00f0a2e0010786693b5478000b1e7d8a0000e08002800060e023403c28bb5ad1e19a4e
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739405464450) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c3203c00038000), (unpackWindows 11 3 5 0x1ad691ad011aa3edad511aa6a8f015800200028000), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739405464450) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 393117337
noncomputable def c1742tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f30c0cc333300f0c00c30c30c33c303f30cccc00f30cf0c00030030c03c300ccc33f30
noncomputable def c1742tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303f4cf3d003f4cc3d33fc4c03d30cf4ccf1303c40cf133cc4c031330c4c331003c4c3f1
noncomputable def c1742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c1742tll c1742tlr
noncomputable def c1742trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc383c0ecf038300eccfcb3ff2cc03b30f2ccccb3f32cc0c8ccfd30ff4cffdcf0cb3cf2
noncomputable def c1742trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc3ccf0c3fc300f0c3cc3cf30c33c30c30f33cecff3b30ce0fc3b3f0ecf33b30c3
noncomputable def c1742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c1742trl c1742trr
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1742t⟩
theorem c1742tll_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tll.values = true := by
  decide +kernel
theorem c1742tlr_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tlr.values = true := by
  decide +kernel
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c1742tll c1742tlr (by decide +kernel) c1742tll_closed c1742tlr_closed
theorem c1742trl_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742trl.values = true := by
  decide +kernel
theorem c1742trr_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742trr.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c1742trl c1742trr (by decide +kernel) c1742trl_closed c1742trr_closed
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 457117337
noncomputable def c1743tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0f1300c4033103cc4c0cc00f333330000c0333003cc00fcc
noncomputable def c1743tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f4c3fd33cf4c0fd033f4033d30cf4cff1333c4c3f1300f40f3d
noncomputable def c1743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1743tll c1743tlr
noncomputable def c1743trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc3b30ce0cc3b330e0fc383ff20c0383cf2cc0c830f20cfcb300e
noncomputable def c1743trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0f3fc300f0c33c3ccf0c0cc30f30c30c3ccf3b3fcecc30f3cc3
noncomputable def c1743tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c1743trl c1743trr
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1743t⟩
theorem c1743tll_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tll.values = true := by
  decide +kernel
theorem c1743tlr_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tlr.values = true := by
  decide +kernel
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1743tll c1743tlr (by decide +kernel) c1743tll_closed c1743tlr_closed
theorem c1743trl_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743trl.values = true := by
  decide +kernel
theorem c1743trr_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743trr.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c1743trl c1743trr (by decide +kernel) c1743trl_closed c1743trr_closed
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 521117337
noncomputable def c1744tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x521590753848548561d07533d00000741d4c5400000000c5010000081c31404014c7532191d0053000001404000500741d308563c01d075a0014c0001d0140000000000c0000004c81c30058f680007405163da00000501
noncomputable def c1744tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xf6850000070200001d4c81c0800144c86617951451075385e5651441d4e17914c1400001c0965141d02e17985650740b85e405141d02e1795215801d02dd5685600740b7551450740b85e4051441d4e179
noncomputable def c1744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 361009181216577) c1744tll c1744tlr
noncomputable def c1744trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x8565102de5219485640b794865145102de5218001440b794860145102de5219651440b7948685684741d593965210074162e51484741d593a158f00001a1e00015320730380000219794165148401d058b8052175321666
noncomputable def c1744trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1452141d4de5b594850753796e15a11d02de5b51484740b796d65211d02de5b014850753796c000041d4c80300015321978cd65147537948601451d4de521945147537948685651d4de521805211d02de5b
noncomputable def c1744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 87865922694) c1744trl c1744trr
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474839566) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x741d4c865075300740740b7532132070001c0000), (unpackWindows 15 3 6 0x215a15948545210148563da5215a15945945145140145000148563c014c000140000), c1744t⟩
theorem c1744tll_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tll.values = true := by
  decide +kernel
theorem c1744tlr_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tlr.values = true := by
  decide +kernel
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 361009181216577) c1744tll c1744tlr (by decide +kernel) c1744tll_closed c1744tlr_closed
theorem c1744trl_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744trl.values = true := by
  decide +kernel
theorem c1744trr_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744trr.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 87865922694) c1744trl c1744trr (by decide +kernel) c1744trl_closed c1744trr_closed
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474839566) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 585117337
noncomputable def c1745tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1033f4c331300c4cc3133cc4cccc30f303f30000c0333030330cfcc
noncomputable def c1745tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0300f0c00030c0383c0e0300f3cf2ccfcb3f32cf0cb3332cc3cb3ff2
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1745t⟩
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tl.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tr.values = true := by
  decide +kernel
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 713117337
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c33133f303ccc30f30c0310c330030c303303330000c00c300fcc0cccc
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0e00fcf3ff2cf3cb33f20c03b3332cfccb3032003c40cfdcf0cb30f2
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 841117337
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37ba00f05e5dee8001df0409a00f05e5dee878666f40001e199954ee878666f53ba00077c1a3ec0000a0774780f0cd801580000a068fb0007814000000006000560007814000a03c32c00000003281
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37bdc333dd302770ccf74d3bdc333dd34ef6782f74c00043334830012782f74f7bd9e0bdd34ef6786693b7bd80f0a2e0012786693b7478000b1e7d8a0000e08002800060e027603c28bb7bd9e19a4e
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739405464450) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c3203c00038000), (unpackWindows 11 3 5 0x1bded3bd813ba3edbdd13ba6e8f015800240028000), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739405464450) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 1033117337
noncomputable def c1748tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f30cfcc3033003cc30f303f30cfcc33330000c0333003cc00ff0
noncomputable def c1748tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f40cfd300f4c33d33cf4c3f103fc40cf1003c4c0f1333c4cff1
noncomputable def c1748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1748tll c1748tlr
noncomputable def c1748trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf33833ce0fc3b3f0ecc33b300e0cc3b303230ff4cffd0c03b330e
noncomputable def c1748trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcc03f30cfcf33f3cc3cc3cf30ff3b3fce0c3cf3cf3
noncomputable def c1748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1748trl c1748trr
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1748t⟩
theorem c1748tll_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tll.values = true := by
  decide +kernel
theorem c1748tlr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tlr.values = true := by
  decide +kernel
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1748tll c1748tlr (by decide +kernel) c1748tll_closed c1748tlr_closed
theorem c1748trl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trl.values = true := by
  decide +kernel
theorem c1748trr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trr.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1748trl c1748trr (by decide +kernel) c1748trl_closed c1748trr_closed
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 1097117337
noncomputable def c1749tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff4c0fd033f4ccfd300c400f1000c03330303300ff1
noncomputable def c1749tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff300fcc33f303fcc33ce33ff730320c0383fce
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1749t⟩
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tl.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tr.values = true := by
  decide +kernel
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 1161117337
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff4c3fd303f40cfd333f4c031003c40ff0000c03330303300ff1
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc3fce00fcc33f30c03833ce33ff7303203fc80fce
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 1225117337
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf30320c03803f3300c400f1000c03330303300cfd
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 72997357
noncomputable def c1752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f3100c70310cc43cccf300cc00c000cc330fcc
noncomputable def c1752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0cff2ffc8c0e30c8cf2c3c430dcc37cf2
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1752t⟩
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tl.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tr.values = true := by
  decide +kernel
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 200997357
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xdc0fc4c3f1c03c73331003c403f1300c433ccccf3300f0000c000f0303303331
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f03c30000c30cecc33b00030c03b30323c3c8cf0d03c370f0d000c800ce
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 584997357
noncomputable def c1754tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3730320fcc4333133cc400f1300c4cfcc0ff30cccc000c0c0cc0cf30cc31
noncomputable def c1754tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c0fc30300c3c0e0000c0f033ffc8f3f2cffc8fcf2cfcc8f0f2ccfc8300e
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1754t⟩
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tl.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tr.values = true := by
  decide +kernel
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 1224997357
noncomputable def c1755t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3cc0c8f0f20c0383331003c433cc000c0c0cc300c40f0d
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1755t⟩
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755t.values = true := by
  decide +kernel
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 137037357
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc373f1c0340f1ccc4f31c3c70313f300310f3003003330cccf30331
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0f003300cfce3c38cce000fff2f3c8ff23ccb0cdcf34c3233c8c0e
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 201037357
noncomputable def c1757tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0310ccc43ff03033033cc0f3c033f0000c030f0033c00ff0
noncomputable def c1757tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcd33f34cccd00f34c3cd03c34cf0d00fc40ff130034c0cd
noncomputable def c1757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1757tll c1757tlr
noncomputable def c1757trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff233fc8fcf200fc8c3f2303c8f0f2cc0c80f3233cc8ccf2
noncomputable def c1757trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c3c030cc0c0f030ff3830030c3383cce0cf380c03
noncomputable def c1757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1757trl c1757trr
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1757t⟩
theorem c1757tll_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tll.values = true := by
  decide +kernel
theorem c1757tlr_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tlr.values = true := by
  decide +kernel
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1757tll c1757tlr (by decide +kernel) c1757tll_closed c1757tlr_closed
theorem c1757trl_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757trl.values = true := by
  decide +kernel
theorem c1757trr_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757trr.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1757trl c1757trr (by decide +kernel) c1757trl_closed c1757trr_closed
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 393037357
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc400f1330c4333133cc4cfcc0ff30cccc000c0c0cc0cf30c031
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0380c03cffc8fff20c038fcf2ccfcb3f32cc0cb3c323c3c8f3f2
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 457037357
noncomputable def c1759tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031cf30fcc00c4ccc00c00ccc3303cc
noncomputable def c1759tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30dcfc400dc0340f10cc73313cc70f1
noncomputable def c1759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1759tll c1759tlr
noncomputable def c1759trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3cbc32c3373cd30c8f32
noncomputable def c1759trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f003300cfce3038f0e3338003
noncomputable def c1759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1759trl c1759trr
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1759t⟩
theorem c1759tll_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tll.values = true := by
  decide +kernel
theorem c1759tlr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tlr.values = true := by
  decide +kernel
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1759tll c1759tlr (by decide +kernel) c1759tll_closed c1759tlr_closed
theorem c1759trl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759trl.values = true := by
  decide +kernel
theorem c1759trr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759trr.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1759trl c1759trr (by decide +kernel) c1759trl_closed c1759trr_closed
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 521037357
noncomputable def c1760tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3000310cf300fcc33f300ccc3333000cc000c000f03033003cc
noncomputable def c1760tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330340f0d003c403f1300340f3133cc40331030c4cc310ccc43f31
noncomputable def c1760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1760tll c1760tlr
noncomputable def c1760trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c833f20c3c8f0f20f3cb3c320fccb3032000c830320f0cb3f32
noncomputable def c1760trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c3c030c3383cce0c00c000e0c03b3ff23cfc83ff23ffc83c0e
noncomputable def c1760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1760trl c1760trr
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1760t⟩
theorem c1760tll_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tll.values = true := by
  decide +kernel
theorem c1760tlr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tlr.values = true := by
  decide +kernel
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1760tll c1760tlr (by decide +kernel) c1760tll_closed c1760tlr_closed
theorem c1760trl_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760trl.values = true := by
  decide +kernel
theorem c1760trr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760trr.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1760trl c1760trr (by decide +kernel) c1760trl_closed c1760trr_closed
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 585037357
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf103c34cf31330c433310fcc4cfcc0ff30cccc000c0c0cc0cf30c031
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c033ffc8300e0f03b33f23cfc8f0f2cf0cb3f323f3cb3ff2
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 713037357
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3331003c4c0cc0cf30c0310f3c033f0000c03f300c3c03ff0
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc300e030cc0333cc0c8f0f20333403cd03f34fcf2
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 777037357
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc333ffc8300e3c3c80f0dcc0c8f3f20fcc4c0310ccc433cc000c0c0cc0ff3000f1
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 841037357
noncomputable def c1764tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c73cc3f30ccc00c00ccc3303cc
noncomputable def c1764tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3700d0c370f1ccc4f3103c73f1
noncomputable def c1764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1764tll c1764tlr
noncomputable def c1764trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf2f3c8f32cf34c32f0cbf32
noncomputable def c1764trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf03330ccfce3038f0e3338033
noncomputable def c1764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1764trl c1764trr
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1764t⟩
theorem c1764tll_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tll.values = true := by
  decide +kernel
theorem c1764tlr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tlr.values = true := by
  decide +kernel
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1764tll c1764tlr (by decide +kernel) c1764tll_closed c1764tlr_closed
theorem c1764trl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764trl.values = true := by
  decide +kernel
theorem c1764trr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764trr.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1764trl c1764trr (by decide +kernel) c1764trl_closed c1764trr_closed
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 1033037357
noncomputable def c1765tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3033cc03f30cfcc30330cccc000c000f00033003cc
noncomputable def c1765tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3303400f100fc4c00d03cc4cf31330c403310ccc43f31
noncomputable def c1765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1765tll c1765tlr
noncomputable def c1765trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc83cf23f3c833f2cfcc830f233c373032cf0c8f0f2
noncomputable def c1765trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc3cce0c0cc0c330c0383c0e0ffcb3ff23ffc830ce
noncomputable def c1765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1765trl c1765trr
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1765t⟩
theorem c1765tll_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tll.values = true := by
  decide +kernel
theorem c1765tlr_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tlr.values = true := by
  decide +kernel
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1765tll c1765tlr (by decide +kernel) c1765tll_closed c1765tlr_closed
theorem c1765trl_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765trl.values = true := by
  decide +kernel
theorem c1765trr_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765trr.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1765trl c1765trr (by decide +kernel) c1765trl_closed c1765trr_closed
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 1097037357
noncomputable def c1766tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc400f1330c4333133cc4cfcc0ff30cccc000c0c0cc0cf30c031
noncomputable def c1766tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0380c33cffc8fff20c038fcf2ccfcb3f32cc0cb3c323c3c8f3f2
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1766t⟩
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tl.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tr.values = true := by
  decide +kernel
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 1161037357
noncomputable def c1767tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c4cfcc0ff30c03133330c3cc000c003f03033033cc
noncomputable def c1767tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f340f0d30334cccd003c40ff10ccc4cf310fcc4030d
noncomputable def c1767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1767tll c1767tlr
noncomputable def c1767trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc8f0f2cf3c8fcf2cfcc800f2cc0cb3c32ccccb30f2
noncomputable def c1767trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc3fce030cc33330f0380ccecffc8fff20c03833ce
noncomputable def c1767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1767trl c1767trr
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1767t⟩
theorem c1767tll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tll.values = true := by
  decide +kernel
theorem c1767tlr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlr.values = true := by
  decide +kernel
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1767tll c1767tlr (by decide +kernel) c1767tll_closed c1767tlr_closed
theorem c1767trl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trl.values = true := by
  decide +kernel
theorem c1767trr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trr.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1767trl c1767trr (by decide +kernel) c1767trl_closed c1767trr_closed
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 1225037357
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3730320fcc4333133cc400f1300c4cfcc0ff30cccc000c0c0cc0cf30cc31
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc0c330c0383c0e003ccf3f2cffc8fcf2cfcc8f0f2ccfc8fff2
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 73077357
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33313cc4c313f330310cc4ccc0f300cc00c300cc3333cc
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc33fcbff2303bc3233cb33dc3c433d30cbcf2
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 841077357
noncomputable def c1770tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c733cc3cf33f3cc0c33330cc000c0c0ccf033033cc
noncomputable def c1770tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf4033d30cf7c33dfccc400f10ccc733313ccc7c03d
noncomputable def c1770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245809) c1770tll c1770tlr
noncomputable def c1770trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc038f0323c3cbf0f23fcf7ff3df3cf43f3dcfcf73032
noncomputable def c1770trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30cfcf33f33cfcc30f33c33bf0cecc0cf30f3
noncomputable def c1770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c1770trl c1770trr
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1770t⟩
theorem c1770tll_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tll.values = true := by
  decide +kernel
theorem c1770tlr_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tlr.values = true := by
  decide +kernel
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245809) c1770tll c1770tlr (by decide +kernel) c1770tll_closed c1770tlr_closed
theorem c1770trl_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770trl.values = true := by
  decide +kernel
theorem c1770trr_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770trr.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c1770trl c1770trr (by decide +kernel) c1770trl_closed c1770trr_closed
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 73117357
noncomputable def c1771tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf330cc33303cc0c3330c00c000cc0300cc
noncomputable def c1771tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f13cc40f1c3c433100c703130c7331
noncomputable def c1771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1771tll c1771tlr
noncomputable def c1771trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8f32fcc8cf2cff4c320cf733dc3f7c32
noncomputable def c1771trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030f0c3330ccceffc8c0e3c38fce
noncomputable def c1771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1771trl c1771trr
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1771t⟩
theorem c1771tll_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tll.values = true := by
  decide +kernel
theorem c1771tlr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tlr.values = true := by
  decide +kernel
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1771tll c1771tlr (by decide +kernel) c1771tll_closed c1771tlr_closed
theorem c1771trl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trl.values = true := by
  decide +kernel
theorem c1771trr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trr.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1771trl c1771trr (by decide +kernel) c1771trl_closed c1771trr_closed
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 137117357
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf403dc0f70f13cc40f1cfc43313f330310f3003003330cccf33331
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0f0c3330cfce3c38cce030fff2f3c8ff23ccb0fdcff4c3233c8c0e
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 201117357
noncomputable def c1773tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33313cc4031c0c43310f333cc00c00ccc330fcc
noncomputable def c1773tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff733d03f70fd00f703dc3c43f1cfc433d
noncomputable def c1773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1773tll c1773tlr
noncomputable def c1773trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e3c3b00e303830e3fcbff23cc8cf2f3c800e
noncomputable def c1773trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c3cf38fcec338cce0f380c3
noncomputable def c1773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1773trl c1773trr
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1773t⟩
theorem c1773tll_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tll.values = true := by
  decide +kernel
theorem c1773tlr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tlr.values = true := by
  decide +kernel
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1773tll c1773tlr (by decide +kernel) c1773tll_closed c1773tlr_closed
theorem c1773trl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trl.values = true := by
  decide +kernel
theorem c1773trr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trr.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1773trl c1773trr (by decide +kernel) c1773trl_closed c1773trr_closed
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 393117357
noncomputable def c1774tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c40fcc300c433cccf33003ccccf300ccc33c30c0cc30c30003000cc0030c03c303ccc
noncomputable def c1774tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cf4c33d03cf4c03d30fc4cff100cf40cf1003c4c0f1cccc73c3100cc4333103cc4ccf1
noncomputable def c1774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c1774tll c1774tlr
noncomputable def c1774trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0383ff20c038fcf23c3c83cf20cfc8ff323ccc83f32cc0c8ccfd30ff4cffd0ccc830f2
noncomputable def c1774trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff0f33c30ff0f3cc30330c3cc30cf0c30c3ccf3b3fcecc33b330e0fc3b3f0ecf33b30c3
noncomputable def c1774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1774trl c1774trr
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1774t⟩
theorem c1774tll_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tll.values = true := by
  decide +kernel
theorem c1774tlr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tlr.values = true := by
  decide +kernel
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c1774tll c1774tlr (by decide +kernel) c1774tll_closed c1774tlr_closed
theorem c1774trl_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774trl.values = true := by
  decide +kernel
theorem c1774trr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774trr.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1774trl c1774trr (by decide +kernel) c1774trl_closed c1774trr_closed
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 457117357
noncomputable def c1775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf703d0cf70f13cc40f1cfc43313f330310f3003003330cccf33331
noncomputable def c1775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3c30ccc33f38f0e33380c3ffcbcf23fc8f32cff4c3233c8c0e
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1775t⟩
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tl.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tr.values = true := by
  decide +kernel
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 521117357
noncomputable def c1776tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333cc30f3033cc00f330ccc3333303cc303303cf0cf3c30cf0000c00cf0333c00ccc
noncomputable def c1776tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc43f3103cc43331cccc70f31c0cc4c03100cc43fccc3f30cfcccff30c331
noncomputable def c1776tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c1776tlll c1776tllr
noncomputable def c1776tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc4cff1ccfc4c3f10cfc40ff100fc70cf1333c4c0f1003c700f1033c703f1
noncomputable def c1776tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff73032c0ff4ccfd00ff4c3fdf3cf70f3d33cf7c33df00f4c33d03cf4c0fd
noncomputable def c1776tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1776tlrl c1776tlrr
noncomputable def c1776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c1776tll c1776tlr
noncomputable def c1776trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cb3cf2cc3cb3f320c3c8f0f233cc80f32c3cc83332c0cc8c332cccc83f32
noncomputable def c1776trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc380f0e30c38030ec0c38330e0c03b3ff23ffc8f3f20cfcb33f20ffcb300e
noncomputable def c1776trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1776trll c1776trlr
noncomputable def c1776trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff3830c3ccf38fcce0cf383fce0f33b30ce3c33b3f0e33c383f0e0c33b3cce
noncomputable def c1776trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff0f3fc3c3f0f33c303f0ccfc33f30c3cc3cf30f0cc33c30c0cc33330c33c3
noncomputable def c1776trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209091) c1776trrl c1776trrr
noncomputable def c1776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200462) c1776trl c1776trr
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c1776t⟩
theorem c1776tlll_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tlll.values = true := by
  decide +kernel
theorem c1776tllr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tllr.values = true := by
  decide +kernel
theorem c1776tll_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c1776tlll c1776tllr (by decide +kernel) c1776tlll_closed c1776tllr_closed
theorem c1776tlrl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tlrl.values = true := by
  decide +kernel
theorem c1776tlrr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tlrr.values = true := by
  decide +kernel
theorem c1776tlr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1776tlrl c1776tlrr (by decide +kernel) c1776tlrl_closed c1776tlrr_closed
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c1776tll c1776tlr (by decide +kernel) c1776tll_closed c1776tlr_closed
theorem c1776trll_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trll.values = true := by
  decide +kernel
theorem c1776trlr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trlr.values = true := by
  decide +kernel
theorem c1776trl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1776trll c1776trlr (by decide +kernel) c1776trll_closed c1776trlr_closed
theorem c1776trrl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trrl.values = true := by
  decide +kernel
theorem c1776trrr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trrr.values = true := by
  decide +kernel
theorem c1776trr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209091) c1776trrl c1776trrr (by decide +kernel) c1776trrl_closed c1776trrr_closed
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200462) c1776trl c1776trr (by decide +kernel) c1776trl_closed c1776trr_closed
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 585117357
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0c800f103cf4cf3130cc433310fcc4c03133f303fcc30f30003030330cccc0cf30cc31
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c0c0300c0c3c0e3ffc8300e0000cf3f23f3cb33f23c3cb3332cfccb30f2cf3cb3ff2
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 713117357
noncomputable def c1778tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf133cc43f31330c43fcc300c433310cf30c0cc333303c0c000c0300c0fc30cfcc
noncomputable def c1778tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf30f03800f33ffc8f3f2cffc8300e3f3cb3f323c3cb3032030f40f3dcf0cb33f2
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1778t⟩
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tl.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tr.values = true := by
  decide +kernel
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 1033117357
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd333f40ff103cc400f103cf40fcc300c4c0cc000c003f00cf303331
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc3ff30cf383fce033cc33f20ffc8f0f233ff730323f3c8300e
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 1097117357
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3fd333f403fd33cf4c03d03cf4c0fd00fc43331003c433cc000c0c0cc300c40ff1
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30cfcc0ff3033cc3fce0c3cc3cf30f338300e0c338f0f233ff730323f3c833ce
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 1161117357
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ff40ffd333f40f3d303f403fd003c4c0310ccc4c0cc000c00ff00cf300ff1
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30ffcc0cf303f383fce0cfcc0ff20c038fcf2cc0c8f0f200fc833ce
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 1225117357
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0ff30c038f0f23f3c80cf303cf43331003c433cc000c0c0cc300c73032
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
