import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c1823M : Machine 4 := unpackMachine4 4662279207
noncomputable def c1823tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c370031cc0c7300d3cf03f3c00000033c0ccf000031
noncomputable def c1823tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cdffc3430cdcc3373f0d33c37cf0d0fc34ff0d
noncomputable def c1823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200461) c1823tll c1823tlr
noncomputable def c1823trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03cfc0fe300ccc0f3303cbc0f2c00c800f2c03c8c0fe
noncomputable def c1823trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f3cfcff3f33003c33f3c0fccc3f3f0fcf33f3
noncomputable def c1823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1823trl c1823trr
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1823t⟩
theorem c1823tll_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tll.values = true := by
  decide +kernel
theorem c1823tlr_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tlr.values = true := by
  decide +kernel
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200461) c1823tll c1823tlr (by decide +kernel) c1823tll_closed c1823tlr_closed
theorem c1823trl_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823trl.values = true := by
  decide +kernel
theorem c1823trr_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823trr.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1823trl c1823trr (by decide +kernel) c1823trl_closed c1823trr_closed
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 5910279207
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x496967c100133a59f040003e8228100120116074004d04581d0260f9d2cc20c580002810000000040000059f4100026002d2cc00000002281
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x260fa0985d306000058b4c1967d162c09800026174c1800168b930659f3a2e00000114e08000504538200014b3e89800008a7483
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252126091729) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4e962d2cf9d2cfa00b4b3e74b3e8228045000afa080010000), (unpackWindows 4 3 5 0x26098300048000), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252126091729) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 5942279207
noncomputable def c1825tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x228162e567d6cc24c4800028183160000a058b900b5b300000000040000059f5100026002d6cc009859f5b30
noncomputable def c1825tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24c5800595593165ad9f260c5beb67c99316fad9f24004beb67c100120116074004d44581d00125ad9f060c596b67c9
noncomputable def c1825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65675905) c1825tll c1825tlr
noncomputable def c1825trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x172600004834c180016ab930656cfaae5c995b3eab97260005aa693175b3e554000004538200015114e0800056cfaa6
noncomputable def c1825trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x172659f55db62e45ad98fd8b93eb663f5c9802d576c09800026174c18000162d30659f558b62e4000185c0983ea2617
noncomputable def c1825tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 9073795) c1825trl c1825trr
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252130285909) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xfad8b5b59f5016b5b3ea228045000afa880010000), (unpackWindows 8 3 5 0x62e404c1726260c9317062c0048000), c1825t⟩
theorem c1825tll_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tll.values = true := by
  decide +kernel
theorem c1825tlr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tlr.values = true := by
  decide +kernel
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65675905) c1825tll c1825tlr (by decide +kernel) c1825tll_closed c1825tlr_closed
theorem c1825trl_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825trl.values = true := by
  decide +kernel
theorem c1825trr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825trr.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 9073795) c1825trl c1825trr (by decide +kernel) c1825trl_closed c1825trr_closed
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252130285909) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 8457479207
noncomputable def c1826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03c0f2033803330c400d0000c0000c4ccd
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1826t⟩
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  decide +kernel
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 8460679207
noncomputable def c1827tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xdc00c43031cc0c4f000000003000cc0000031
noncomputable def c1827tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c8f0cd000c830cd30034300dcc03730cd
noncomputable def c1827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c1827tll c1827tlr
noncomputable def c1827trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033303380033c00cc00ce303c8000ec003b00ce
noncomputable def c1827trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003f33f33003cc3f3c03cc03f3c0fcc33f3
noncomputable def c1827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1827trl c1827trr
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c1827t⟩
theorem c1827tll_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tll.values = true := by
  decide +kernel
theorem c1827tlr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tlr.values = true := by
  decide +kernel
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c1827tll c1827tlr (by decide +kernel) c1827tll_closed c1827tlr_closed
theorem c1827trl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827trl.values = true := by
  decide +kernel
theorem c1827trr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827trr.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1827trl c1827trr (by decide +kernel) c1827trl_closed c1827trr_closed
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 8463879207
noncomputable def c1828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f03380330fcc00d33340310000c0030c40f2
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1828t⟩
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  decide +kernel
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 8470279207
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd3334f3133c4ff13c000310000c000c00c31
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf00cc33303c80ce0f383f3
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 8473479207
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd3334f3133c4ff100c4c310000c003c00331
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf00cc33303c80ce0f383f3
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 8476679207
noncomputable def c1831tllll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x553cb24a968b104a44a968b104a24a968553ca24a968b104b24a96800259c86ca8b104cac990800000000400002400e3840002410e3840b104cae9908
noncomputable def c1831tlllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x84840021815848c002181500000020a0184840001815848c00018154c240000a01182c0000a01b104b44a968553cb44a96818240000a014c2c0000a01
noncomputable def c1831tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5857433921896) c1831tllll c1831tlllr
noncomputable def c1831tllrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x8d7429462918d742966291553c0024c6d0024db4547d0025fca547d24a4000363924a400236390024105201d000071c242500024362425553c0004c6d
noncomputable def c1831tllrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xa74d8deb0f5b104b19b4ed12e58deb0f5734d8deb0f5b10429484c5b10429684c58d44b1976b18d44a197eb98d44b197eb9b104a19b4ed
noncomputable def c1831tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9707869271729) c1831tllrl c1831tllrr
noncomputable def c1831tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9664012317) c1831tlll c1831tllr
noncomputable def c1831tlrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x553ca19b4fdb104b19b4fd734f0deb0f5a74f0deb0f5b104a19b4fd734dfdeb0f5a74dfdeb0f5734dddeb0f5a74dddeb0f512e5fdeb0f512e70deb0f5
noncomputable def c1831tlrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xa7612548d05736174c8d05a76174c8d0573612548d05553cb33b4fd736164c8d05b104a33b4fd553ca33b4fdb104b33b4fda76164c8d05
noncomputable def c1831tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5857447884029) c1831tlrll c1831tlrlr
noncomputable def c1831tlrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x1050e024230005282612aa2548d3db1042948585b1042968585255ca337f21255cb337f21a7622548d058d74294c3118d74296c31112a92548d3d
noncomputable def c1831tlrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x1fca3e4a84842963232848c29632320000db43e4a9e980052c2e848429432329e98005282642300052c2e46300052c2e848c2943232
noncomputable def c1831tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4823248611366) c1831tlrrl c1831tlrrr
noncomputable def c1831tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7929085594885) c1831tlrl c1831tlrr
noncomputable def c1831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1298654998773) c1831tll c1831tlr
noncomputable def c1831trlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x12a9fde7b1a7361fde7b1a12a9dde7b1a7361dde7b1aa761dde7b1a12a98de7b1a73618de7b1a553c296669a004801b68a6004811b68a6a7618de7b1a
noncomputable def c1831trllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xb118a31bd765518b31bd76b118cbfbd4600499bf955e5518a31bd765518cbbbd46b118cbbbd4612ab0de7b1a73630de7b1aa7630de7b1a5518cbfbd46
noncomputable def c1831trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11502457092890) c1831trlll c1831trllr
noncomputable def c1831trlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x251f12034230000160b9e980001203000028712030001a1f1203b118b61bd76423000012035518a61bd76b118a61bd765518b61bd7646300001203
noncomputable def c1831trlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x836829648678308105465b836829448679f68294486783080054253830810542539e98000160b12400001c1712400021c178308005465b
noncomputable def c1831trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4823248279051) c1831trlrl c1831trlrr
noncomputable def c1831trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 12169977642358) c1831trll c1831trlr
noncomputable def c1831trrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x836829688cf9f6829688cf0026f3d72ab836829488cf9f6829488cf8308b1958878308a195c8f004800e5273004810e52738308a1958878308b195c8f
noncomputable def c1831trrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xb118a24bb5312a8a33913f12a8b33913f5518a24bb5312a99bf9f2bb118caca33312a811b9ed300499c8aedb12a8cbf9f2bb118caea333
noncomputable def c1831trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1282049547987) c1831trrll c1831trrlr
noncomputable def c1831trrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xa760a31837b7360b31837b734ef3da763a74ef3da7637360a31837b5518b44bb53b118b44bb53b118b24bb535518a44bb53b118a44bb5312e6f3da763
noncomputable def c1831trrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xa760b61837b7360a61837ba760a61837b7360b61837ba760cbf837b73619bf837b7360cbb837ba760cbb837b7360cbf837ba7619bf837b
noncomputable def c1831trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11502110212987) c1831trrrl c1831trrrr
noncomputable def c1831trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5847784930131) c1831trrl c1831trrr
noncomputable def c1831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10954357491815) c1831trl c1831trr
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5857304929946) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 34 2 7 0x2d84a61c379fde77798de7f299c82d10a4466fccbf32ecdb42ccca332cc4a3132b8cac2c90a24046c01b2c64a190a58294043800e04140050008000), (unpackWindows 19 2 7 0x29d873629d3734d54fb119546830ac4112e44aa9e9a1238484012463108c0024000), c1831t⟩
theorem c1831tllll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tllll.values = true := by
  decide +kernel
theorem c1831tlllr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlllr.values = true := by
  decide +kernel
theorem c1831tlll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5857433921896) c1831tllll c1831tlllr (by decide +kernel) c1831tllll_closed c1831tlllr_closed
theorem c1831tllrl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tllrl.values = true := by
  decide +kernel
theorem c1831tllrr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tllrr.values = true := by
  decide +kernel
theorem c1831tllr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9707869271729) c1831tllrl c1831tllrr (by decide +kernel) c1831tllrl_closed c1831tllrr_closed
theorem c1831tll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9664012317) c1831tlll c1831tllr (by decide +kernel) c1831tlll_closed c1831tllr_closed
theorem c1831tlrll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlrll.values = true := by
  decide +kernel
theorem c1831tlrlr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlrlr.values = true := by
  decide +kernel
theorem c1831tlrl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5857447884029) c1831tlrll c1831tlrlr (by decide +kernel) c1831tlrll_closed c1831tlrlr_closed
theorem c1831tlrrl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlrrl.values = true := by
  decide +kernel
theorem c1831tlrrr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlrrr.values = true := by
  decide +kernel
theorem c1831tlrr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4823248611366) c1831tlrrl c1831tlrrr (by decide +kernel) c1831tlrrl_closed c1831tlrrr_closed
theorem c1831tlr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7929085594885) c1831tlrl c1831tlrr (by decide +kernel) c1831tlrl_closed c1831tlrr_closed
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1298654998773) c1831tll c1831tlr (by decide +kernel) c1831tll_closed c1831tlr_closed
theorem c1831trlll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trlll.values = true := by
  decide +kernel
theorem c1831trllr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trllr.values = true := by
  decide +kernel
theorem c1831trll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11502457092890) c1831trlll c1831trllr (by decide +kernel) c1831trlll_closed c1831trllr_closed
theorem c1831trlrl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trlrl.values = true := by
  decide +kernel
theorem c1831trlrr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trlrr.values = true := by
  decide +kernel
theorem c1831trlr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4823248279051) c1831trlrl c1831trlrr (by decide +kernel) c1831trlrl_closed c1831trlrr_closed
theorem c1831trl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 12169977642358) c1831trll c1831trlr (by decide +kernel) c1831trll_closed c1831trlr_closed
theorem c1831trrll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trrll.values = true := by
  decide +kernel
theorem c1831trrlr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trrlr.values = true := by
  decide +kernel
theorem c1831trrl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1282049547987) c1831trrll c1831trrlr (by decide +kernel) c1831trrll_closed c1831trrlr_closed
theorem c1831trrrl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trrrl.values = true := by
  decide +kernel
theorem c1831trrrr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trrrr.values = true := by
  decide +kernel
theorem c1831trrr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11502110212987) c1831trrrl c1831trrrr (by decide +kernel) c1831trrrl_closed c1831trrrr_closed
theorem c1831trr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5847784930131) c1831trrl c1831trrr (by decide +kernel) c1831trrl_closed c1831trrr_closed
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10954357491815) c1831trl c1831trr (by decide +kernel) c1831trl_closed c1831trr_closed
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5857304929946) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 8479879207
noncomputable def c1832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334cf13fc400d00c4c310000c003c00f31
noncomputable def c1832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf00cc33303c80ce0f383f3
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1832t⟩
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tl.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tr.values = true := by
  decide +kernel
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 8489479207
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c33430cdcc334300dc0034c00dcc0373031c00c430313c00000000c0033000000c4000d
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00fccfccc00f30fcc03f3c0fcc33f3c00ccc0fe000cc00fec03c8c0f2c03f8c033
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 8502279207
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff100343313cc4cf10f000310000c003c00c31
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c3f3c03f30f0ff80333f340f203f8333
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 8505479207
noncomputable def c1835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd3334cf10fc4ff100c4c310000c003c00f31
noncomputable def c1835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c3f3c03f30f0ff803303c83f203f8333
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1835t⟩
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tl.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tr.values = true := by
  decide +kernel
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 8508679207
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f34cf13fc400d00c4c310000c003c00f31
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf00cc3330fc80fe0ff83f3
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 8511879207
noncomputable def c1837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03c0f203f803330c400d0000c0000c4ccd
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1837t⟩
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  decide +kernel
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 9750279207
noncomputable def c1838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c0ce0fcf00f30c4ccd000030000c40f2
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1838t⟩
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  decide +kernel
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 9782279207
noncomputable def c1839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc0f203fb00f33343313cc403100003c030c4fcd
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1839t⟩
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  decide +kernel
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 11030279207
noncomputable def c1840tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x215a141370b09000000002140400004dc085018568400002c2495a170b7105800000000008000000413702002568402dc416002562d971068
noncomputable def c1840tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x21470259a34000b65c5668d4dc2d97100958b7106a1495a17023965500025c085587400093957961d25684008e5954000965c41359
noncomputable def c1840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 38656890397) c1840tll c1840tlr
noncomputable def c1840trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x851c90300025c08e556968560002dc865a159370b7218959a70b65c3600000e55e1c0800007104dc262566802d970d800090023955a
noncomputable def c1840trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x958239585ec959a00b70d4325669c2dc350d68560000a13b009580002385c02564dc08e17000002395789d68564dc0a13b
noncomputable def c1840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1440860419) c1840trl c1840trr
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1881229058) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 6 0xe55e2d97104dc70b7002dc70b6402d908e55c41365c41c08e00239370b0002dc085002153702000080000), (unpackWindows 6 3 6 0x25684959a5a1580256000240000), c1840t⟩
theorem c1840tll_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tll.values = true := by
  decide +kernel
theorem c1840tlr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tlr.values = true := by
  decide +kernel
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 38656890397) c1840tll c1840tlr (by decide +kernel) c1840tll_closed c1840tlr_closed
theorem c1840trl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trl.values = true := by
  decide +kernel
theorem c1840trr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trr.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1440860419) c1840trl c1840trr (by decide +kernel) c1840trl_closed c1840trr_closed
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1881229058) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 11062279207
noncomputable def c1841tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x25684008e593555a10023964d25684000e593400090021561d00024e4de587555a10003964d000000002140555a100b75058856840000140555a100575058000000000080095a1005750582568402dd416215a100000b09
noncomputable def c1841tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x24008e4d69668d000393620000000851c0895562dd41a8555558b7506a140000393787025555857506a14025615d41a852555857506a15668d0001587525554e4de593555553937964d59a34000b61d402562dd41a85
noncomputable def c1841tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2565055419981) c1841tll c1841tlr
noncomputable def c1841trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x5a158000084ed68560000a13b25668039378dc000008e4de2768d60000038bd559a00e4de3768d600000385c00000851c903000013787240d685600015d8625558e4de4da955563937936a5a158000b7618025600008e17
noncomputable def c1841trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x955608e4e17b55558239385ed555600e4e17b00958039385ec955600e4e17b00958239385ec02554de4d55b255553793556d559a00b74d4355668015d350c959a00b74d43000253793556d55554de4d55b
noncomputable def c1841tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 164488663223619) c1841trl c1841trr
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2569350386538) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x3937802dd00574239300e4c008e00038000b002140005000080000), (unpackWindows 14 3 6 0x5568495a155668959a5a159555625558025655554955500955668d000240000), c1841t⟩
theorem c1841tll_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tll.values = true := by
  decide +kernel
theorem c1841tlr_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tlr.values = true := by
  decide +kernel
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2565055419981) c1841tll c1841tlr (by decide +kernel) c1841tll_closed c1841tlr_closed
theorem c1841trl_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841trl.values = true := by
  decide +kernel
theorem c1841trr_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841trr.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 164488663223619) c1841trl c1841trr (by decide +kernel) c1841trl_closed c1841trr_closed
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2569350386538) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 14857479207
noncomputable def c1842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f2003cb00f23c33430cdcc337f0cd300343031000340031000033000c00c7c00d
noncomputable def c1842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300ffc03f3cfcc33f3ccfcff3f330fcc03f3c0fcc00330033b00cec00cfc3f3
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1842t⟩
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tl.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tr.values = true := by
  decide +kernel
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 14860679207
noncomputable def c1843tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300dcc0c4c00df00370031000033000000c43031
noncomputable def c1843tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xec03c8c0f2f03c80032cc334f0cdfc33400f2
noncomputable def c1843tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1843tll c1843tlr
noncomputable def c1843trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3300cc00f3c03cfc0ce0033b00ce3033b0033
noncomputable def c1843trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fff3f3300ff33f330fcfc3f30cfccf3f3
noncomputable def c1843tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197619) c1843trl c1843trr
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1843t⟩
theorem c1843tll_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tll.values = true := by
  decide +kernel
theorem c1843tlr_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tlr.values = true := by
  decide +kernel
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1843tll c1843tlr (by decide +kernel) c1843tll_closed c1843tlr_closed
theorem c1843trl_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843trl.values = true := by
  decide +kernel
theorem c1843trr_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843trr.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197619) c1843trl c1843trr (by decide +kernel) c1843trl_closed c1843trr_closed
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 14863879207
noncomputable def c1844tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cbf0cd003cb30cdf003430cd3c337000d0c0c4000d000c400000c0033000c00c4c00d
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00fc003f300fcf3f30cfcf33f3fcfccc3f300fcf03f3000cfc0f20033b00cec00cfc3f3
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1844t⟩
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tl.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tr.values = true := by
  decide +kernel
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 14870279207
noncomputable def c1845tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9a000ad3d02693c2b4f40048045a1d00000008a040004f022810013811687409a00b886802693be21a134780005080000000040000042781004d1f09e14229a68000281
noncomputable def c1845tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d340001aad34d42786ab0000229d20c09a000279702693c09e5c0006213c264d3400170d8000004538200137c427469a6e213be100018114e0934d4277c36
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1232144849) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4ef884f002e213be213be205c430228045000b3c080010000), (unpackWindows 4 3 5 0x4d3404d00048000), c1845t⟩
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845tl.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845tr.values = true := by
  decide +kernel
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1232144849) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 14889479207
noncomputable def c1846tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00373031300370031000033000000c43031
noncomputable def c1846tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c800f2c03c8f0cdcc03430cdcc337f0cd
noncomputable def c1846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1846tll c1846tlr
noncomputable def c1846tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00fff3f3300ff33f3f0fcc33f33cfcf03f3300cc03f3f03f800fec03f8c0fec00ccc3f3
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1846t⟩
theorem c1846tll_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tll.values = true := by
  decide +kernel
theorem c1846tlr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tlr.values = true := by
  decide +kernel
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1846tll c1846tlr (by decide +kernel) c1846tll_closed c1846tlr_closed
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tr.values = true := by
  decide +kernel
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 14895879207
noncomputable def c1847tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00d0c0c730313003400310000330003c0030031
noncomputable def c1847tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c800f2c03c8f0cdcc03430cdcc337f0cd
noncomputable def c1847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1847tll c1847tlr
noncomputable def c1847trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3300cc03f3c0fcfc0fe003fb00fe303fb0033
noncomputable def c1847trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0ffc03f0c0fff3f30cfcf33f33cfccc03f
noncomputable def c1847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c1847trl c1847trr
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1847t⟩
theorem c1847tll_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tll.values = true := by
  decide +kernel
theorem c1847tlr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tlr.values = true := by
  decide +kernel
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1847tll c1847tlr (by decide +kernel) c1847tll_closed c1847tlr_closed
theorem c1847trl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847trl.values = true := by
  decide +kernel
theorem c1847trr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847trr.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c1847trl c1847trr (by decide +kernel) c1847trl_closed c1847trr_closed
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 14902279207
noncomputable def c1848tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd36d09e61a29a68000281026802e61a34db00b9868026909e61a1347c2795086d9e02e5500000427910000000000401b6780001004d1e0001421b67c279540
noncomputable def c1848tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x497309d100133cc27474db172ad3d02693cab4f74db4f2ad3d001391168774db0002d3d00000008a040004f222810012011687409a000ad3d
noncomputable def c1848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3137070957185) c1848tll c1848tlr
noncomputable def c1848trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6db400172d934d6613cb600019114e080006613ca64d3400172da9a6e613b65b69b984ed96da6cf309d9b69a5cc27669a6cf309d9b69a0016d940000045382
noncomputable def c1848trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x34db17307cfd36d3cc1f3db6d00b96ab4d3509e5aadb6d42796ab02680009e5c09a4f227970000229d20db6d000068bd36c0001e5d34d00006ab
noncomputable def c1848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1884792372406) c1848trl c1848trr
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2862217365977) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x109e405ce6139e605cc32228045000b3c880010000), (unpackWindows 8 3 5 0x6db49a6b4db0134b69b4d340048000), c1848t⟩
theorem c1848tll_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tll.values = true := by
  decide +kernel
theorem c1848tlr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlr.values = true := by
  decide +kernel
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3137070957185) c1848tll c1848tlr (by decide +kernel) c1848tll_closed c1848tlr_closed
theorem c1848trl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trl.values = true := by
  decide +kernel
theorem c1848trr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trr.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1884792372406) c1848trl c1848trr (by decide +kernel) c1848trl_closed c1848trr_closed
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2862217365977) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 14911879207
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c8c0f2fc33730cd3c33400f2f00343031300340031000033000c00c430cd
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03ff00fcf3f30cfcf33f3fcfcf03f330fcf0033003fb00fe00fcfc3f3
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 16150279207
noncomputable def c1850tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c73031030c43f0000000330003c000031
noncomputable def c1850tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc433f1ccfc43cf1cfcc430f1cc3c73cf1
noncomputable def c1850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c1850tll c1850tlr
noncomputable def c1850trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f38ccce00f3800f20303430cd0f334c0ce
noncomputable def c1850trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cfccc3f30cfc03f333f38033303cccc03f
noncomputable def c1850tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c1850trl c1850trr
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1850t⟩
theorem c1850tll_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tll.values = true := by
  decide +kernel
theorem c1850tlr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tlr.values = true := by
  decide +kernel
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c1850tll c1850tlr (by decide +kernel) c1850tll_closed c1850tlr_closed
theorem c1850trl_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850trl.values = true := by
  decide +kernel
theorem c1850trr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850trr.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c1850trl c1850trr (by decide +kernel) c1850trl_closed c1850trr_closed
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 16182279207
noncomputable def c1851t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc00f2303f803f3cc0c40f0d0000033c0000c430cd
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1851t⟩
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851t.values = true := by
  decide +kernel
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 21257479207
noncomputable def c1852tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xdc00c43031cc0c4f0c00000030c0cc3000031
noncomputable def c1852tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cd0cc37330d0c337030d0c037300d00c34c30d
noncomputable def c1852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c1852tll c1852tlr
noncomputable def c1852trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3303380033300cc00ce003cb00f2303cb00ce
noncomputable def c1852trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ff33f3300fcc3f3303cc03f3c0fcc33f3
noncomputable def c1852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1852trl c1852trr
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c1852t⟩
theorem c1852tll_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tll.values = true := by
  decide +kernel
theorem c1852tlr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tlr.values = true := by
  decide +kernel
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c1852tll c1852tlr (by decide +kernel) c1852tll_closed c1852tlr_closed
theorem c1852trl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trl.values = true := by
  decide +kernel
theorem c1852trr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trr.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1852trl c1852trr (by decide +kernel) c1852trl_closed c1852trr_closed
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 21260679207
noncomputable def c1853tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0370031cc0c4f0c00000030c0cc3000031
noncomputable def c1853tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33430cdcc334330d00c37030d30c37330d
noncomputable def c1853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1853tll c1853tlr
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00ff33f3300fcc3f300fcf03f30cfcf00f3300cc00f3c003800f2c03c8c0f230338c0f3
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c1853t⟩
theorem c1853tll_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tll.values = true := by
  decide +kernel
theorem c1853tlr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tlr.values = true := by
  decide +kernel
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1853tll c1853tlr (by decide +kernel) c1853tll_closed c1853tlr_closed
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 21263879207
noncomputable def c1854tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f30033c0333003cc0cf300f0c00330030c000000c0c0cc3030cc0
noncomputable def c1854tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033130cc70031cc0c403310ff033fc003f030fc033f000031
noncomputable def c1854tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209856) c1854tlll c1854tllr
noncomputable def c1854tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030d30c34300dcc034030d33cc43f31cccc40f31c3cc73f31
noncomputable def c1854tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccdcf33430cdcc334f0cd33c343f0dccc340f0dc3c373f0d
noncomputable def c1854tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1854tlrl c1854tlrr
noncomputable def c1854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c1854tll c1854tlr
noncomputable def c1854trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3cb3cf2033cb0cf2333c800f2c03c83fcd0cf3733cdcff34c0f2
noncomputable def c1854trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf300fccc0f3033cf0cf3300cc00f30333b0cce3333b00f3
noncomputable def c1854trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1854trll c1854trlr
noncomputable def c1854trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc0cff003f300ffc03f03fcf0ff330fcc33f3ccfcccff3
noncomputable def c1854trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffcccff00fff03ff33cffcf3ff0cfc0f3fc3cfcc0ff
noncomputable def c1854trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49983) c1854trrl c1854trrr
noncomputable def c1854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197619) c1854trl c1854trr
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c1854t⟩
theorem c1854tlll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlll.values = true := by
  decide +kernel
theorem c1854tllr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tllr.values = true := by
  decide +kernel
theorem c1854tll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209856) c1854tlll c1854tllr (by decide +kernel) c1854tlll_closed c1854tllr_closed
theorem c1854tlrl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlrl.values = true := by
  decide +kernel
theorem c1854tlrr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlrr.values = true := by
  decide +kernel
theorem c1854tlr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1854tlrl c1854tlrr (by decide +kernel) c1854tlrl_closed c1854tlrr_closed
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c1854tll c1854tlr (by decide +kernel) c1854tll_closed c1854tlr_closed
theorem c1854trll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trll.values = true := by
  decide +kernel
theorem c1854trlr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trlr.values = true := by
  decide +kernel
theorem c1854trl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1854trll c1854trlr (by decide +kernel) c1854trll_closed c1854trlr_closed
theorem c1854trrl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trrl.values = true := by
  decide +kernel
theorem c1854trrr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trrr.values = true := by
  decide +kernel
theorem c1854trr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49983) c1854trrl c1854trrr (by decide +kernel) c1854trrl_closed c1854trrr_closed
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197619) c1854trl c1854trr (by decide +kernel) c1854trl_closed c1854trr_closed
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
