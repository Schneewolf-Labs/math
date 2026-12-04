import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def c621M : Machine 4 := unpackMachine4 17664717387
noncomputable def c621tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1514e5f5911965397d6446597d5f5932ccad6ba4801517d5f5919965f57d642a3203ae9200005397714000a001e8800005207100000000004000005dc710000017d5dc532cc9d6ba48
noncomputable def c621tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a3203d250b2ccdf5766a2a337d5d8e8002ddc740a000b481d028a8cd39763a6658b5d39940541d74e654658b5d399400040e228100000008a0400038e2281000003d2054002800040a
noncomputable def c621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1758339890532) c621tll c621tlr
noncomputable def c621trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a33abeaecf2cceafabb3000bcbeae8c0541e90c9f000babeae8c002ae9cba30151abbb27c00072ee38300007a40e0c0540000383cb3275d25cb2ccad749720001abb8e0c05472eec9f
noncomputable def c621trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11962e9ccdf6658ba7337d19672facdf4659abeb37d9966afacdf6659cbeb37d99900eb5d3666475ad74f2ccae9cbb3cb33cbeaecca8cae9cbb34664001d74d9992d6b5d3
noncomputable def c621tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 725030513587) c621trl c621trr
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3490956539498) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x174e72fad5f54e5efabad743ae803d0f4872eed5dcb5aceb580eba40f771c0038000), (unpackWindows 7 3 5 0x19664a8cb32c465802a00028000), c621t⟩
theorem c621tll_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tll.values = true := by
  decide +kernel
theorem c621tlr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tlr.values = true := by
  decide +kernel
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1758339890532) c621tll c621tlr (by decide +kernel) c621tll_closed c621tlr_closed
theorem c621trl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621trl.values = true := by
  decide +kernel
theorem c621trr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621trr.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 725030513587) c621trl c621trr (by decide +kernel) c621trl_closed c621trr_closed
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3490956539498) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 17664717427
noncomputable def c622tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xf2d82d85800044b62075b0521f1cb2d8581487cb2cb6160521f60b2d85800001881b445000050001d820000000000080000006121c2000000188070800521f0072d858
noncomputable def c622tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1482cb6207d0001400002028000060b6203d00044b61431d401481cb6207d0000121c2140400008070850101174b2d85200045d60b614800000000021404000000761215
noncomputable def c622tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4797960164480) c622tll c622tlr
noncomputable def c622trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1481d849f1f00520b6207c7c0148000007030000076121c0c00002d8807031487c72d85a08521f2cb616820001588072028000f2d8516321487c01d85928521f60b61682
noncomputable def c622trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x21f58b60b2d8c87d61cb2cb6321f58b2cb2d8c87d660b2cb6300f5982d82d4c87d60001cb6300001850c3d1c03d61cb60b5300f58b2d82d4c87d60072cb63
noncomputable def c622tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22238731043) c622trl c622trr
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 23104440330) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 6 0x2d88182d82cb6072d800760b6141d848b60b60b2cb2cb1cb2c01cb6201d84870001c0000), (unpackWindows 6 3 6 0x1487c00110003c0148000140000), c622t⟩
theorem c622tll_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tll.values = true := by
  decide +kernel
theorem c622tlr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tlr.values = true := by
  decide +kernel
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4797960164480) c622tll c622tlr (by decide +kernel) c622tll_closed c622tlr_closed
theorem c622trl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622trl.values = true := by
  decide +kernel
theorem c622trr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622trr.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22238731043) c622trl c622trr (by decide +kernel) c622trl_closed c622trr_closed
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 23104440330) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 17664717447
noncomputable def c623tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6d6d5b4800000008a04a8edaabb482a3ab5aed20a8ed56bb48001abb56d200028007b202a3a03aed200005bc7100000000004000005a0710000016f65e50a8e9d6bb48
noncomputable def c623tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb6f1d028a8e80f6942015155dbdd4002800040a000b681d028007d6ded65015075dbdd40005ab6f350001e388a0400000f6815001ebb7b5940542d76f75
noncomputable def c623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68035201) c623tll c623tlr
noncomputable def c623trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1515b7ba7c002aedeca300015b78e0c0541ed0e9f0150bb7ba7ca8edab697a01500000e0ca8ead7697a001b5b7a5a8a8e9d7697a2a3b55da5e80001ed0383
noncomputable def c623trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x36555dabec0d95ab6afb47655b5576c0d91d76afb0364b5dabed1d9556b5db47656aad76d1d91d6b5db4764001d76d1d900eb5db4764b5ad76d1d92ed55db
noncomputable def c623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96315071) c623trl c623trr
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1793976682) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x15b7976f5ab6aaecb5d8ebb00f6adaabb54f685aabaad6b5aceb580ebb78f681c0038000), (unpackWindows 5 3 5 0x151d001a02a00028000), c623t⟩
theorem c623tll_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tll.values = true := by
  decide +kernel
theorem c623tlr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tlr.values = true := by
  decide +kernel
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68035201) c623tll c623tlr (by decide +kernel) c623tll_closed c623tlr_closed
theorem c623trl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trl.values = true := by
  decide +kernel
theorem c623trr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trr.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96315071) c623trl c623trr (by decide +kernel) c623trl_closed c623trr_closed
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1793976682) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 17664717487
noncomputable def c624tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a32b5ae9200fcad6ba482a3275ae9200fc9d6ba48001ab5ae9200028007a202a3203ae920000534710000000000400000520710000014d5de500069d6ba48
noncomputable def c624tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d34740a2a3203d2508007ad74d65000a0001028002d20740a0000b5d34d40541d74d6500010388a0400068e2281000003d20540542d74d65
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c624tll c624tlr
noncomputable def c624trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x542e9ac9f000aba6ae8c0001e903830000ba68e0c0541e90c9f2a32b5d25a80fcad7496a2a3275d25a80fc9d7496a001ab5d25a80540000383
noncomputable def c624trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f992d6b5d3001eba6b37df991d6b5d30364b5ad74d1992d6b5d37e6403ad74c0d91d6b5d34664001d74c0d900eb5d3466403ad74d1991d6b5d3
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48867007) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1775716714) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5d34b5d0eba00f43d20b5aceb580eba68f481c0038000), (unpackWindows 7 3 5 0x7e4a8c800f001a02a00028000), c624t⟩
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tll.values = true := by
  decide +kernel
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlr.values = true := by
  decide +kernel
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trl.values = true := by
  decide +kernel
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trr.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48867007) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1775716714) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 18944717367
noncomputable def c625tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f30c0cc33330c3cc0f30033c00000000c00c3003fc0
noncomputable def c625tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc20cc083f020c308300200cc4030d03c343c02
noncomputable def c625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c625tll c625tlr
noncomputable def c625trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cccf33cfcccc0f3cf0ccc333cc0cc0c33330cf3333
noncomputable def c625trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f300fccc3f30cfccff3cf3ccc3f3ccfcf3ff3
noncomputable def c625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c625trl c625trr
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c625t⟩
theorem c625tll_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tll.values = true := by
  decide +kernel
theorem c625tlr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tlr.values = true := by
  decide +kernel
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c625tll c625tlr (by decide +kernel) c625tll_closed c625tlr_closed
theorem c625trl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trl.values = true := by
  decide +kernel
theorem c625trr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trr.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c625trl c625trr (by decide +kernel) c625trl_closed c625trr_closed
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 21504717207
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330830d3008f023f0003100000c03300331
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f300cf033cccf3f3
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 22787917207
noncomputable def c627tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd6eb5ae480b5b9d6b920bd6e75ae480b5bad6b920000a001e480b5b80eb920000000004000003d871000001261c402f5b80eb920
noncomputable def c627tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f5d2d728302d7475ca0c2f5d1d728302d74b5ca0c0b5d00f2830bd74f63e0c0b5d498f830bd75263e0c2f5d00f2830
noncomputable def c627tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780943292464) c627tlll c627tllr
noncomputable def c627tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd6f2676a84b5bbd9daa1bd6ef676a84b5bc99daa1000003c9854002bd99aa10000c388a040003d8f6150001263d854002c999aa1
noncomputable def c627tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b7ab1f0be9016ab5c9976b7aad7265d016ac7c2fa405a9d7265dadeaf63d97405ac98f65dadeb263d976b7a9d7265d
noncomputable def c627tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24357959261) c627tlrl c627tlrr
noncomputable def c627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c627tll c627tlr
noncomputable def c627trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd6f263d108b5bbd8f442bd6ef63d108b5bc98f442000a0001028002bd8740aadea7942fa405aae50be9adeab942fa4002c98740a
noncomputable def c627trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b7ab1ecd76016ac7b359805a9e4cd66016ab933598b5bad72442bd6e03c9108b5b9d72442bd6e75c910af5bad72442
noncomputable def c627trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780477080642) c627trll c627trlr
noncomputable def c627trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadd0b933afc0542e4cc9fadd0c7b3afeb741e4cebf00007930e0c05431ecc9fadeab9335d805400003830000c7b0e0c0541e4cc9f
noncomputable def c627trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f5bae4c7d7bd6ec7b1f5c002ae4c7d72d6eb931f5c002b1ec7d7add003ad72eb741d6b5cbadd0b5ad72cb5bb1ec7d7
noncomputable def c627trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986076042699) c627trrl c627trrr
noncomputable def c627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987852615030) c627trl c627trr
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24325196777) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xb5c8eb900f2931ef63d7261e4c63d8b5aceb580eb930ef61c0038000), (unpackWindows 6 3 5 0x2f5b96b7adea02d40028000), c627t⟩
theorem c627tlll_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tlll.values = true := by
  decide +kernel
theorem c627tllr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tllr.values = true := by
  decide +kernel
theorem c627tll_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780943292464) c627tlll c627tllr (by decide +kernel) c627tlll_closed c627tllr_closed
theorem c627tlrl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tlrl.values = true := by
  decide +kernel
theorem c627tlrr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tlrr.values = true := by
  decide +kernel
theorem c627tlr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24357959261) c627tlrl c627tlrr (by decide +kernel) c627tlrl_closed c627tlrr_closed
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c627tll c627tlr (by decide +kernel) c627tll_closed c627tlr_closed
theorem c627trll_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trll.values = true := by
  decide +kernel
theorem c627trlr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trlr.values = true := by
  decide +kernel
theorem c627trl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780477080642) c627trll c627trlr (by decide +kernel) c627trll_closed c627trlr_closed
theorem c627trrl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trrl.values = true := by
  decide +kernel
theorem c627trrr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trrr.values = true := by
  decide +kernel
theorem c627trr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986076042699) c627trrl c627trrr (by decide +kernel) c627trrl_closed c627trrr_closed
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987852615030) c627trl c627trr (by decide +kernel) c627trl_closed c627trr_closed
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24325196777) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 22794317207
noncomputable def c628tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c9c54b5b801baa9bd7804b650000000022810000e488a06f5e0009918000a00264a2bcc00099180000000040000049c91002d780026460b5e012d940
noncomputable def c628tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5aa5b2bf1adea96cafc405a8132bf1adea04cafc797a8132bf1000b276eaa4b5e0132be1af2e006eaa4b5b813baa9bd6e04eeaa6f5e0132be1
noncomputable def c628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254377364137) c628tll c628tlr
noncomputable def c628trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbd6e04b552ab7a8000e6ebd6e002552abcb800954a2d6e04b552af5e0000c262d7804ca0e8002800050aaf300000c0af5e0000302000b2725428b5b800954a
noncomputable def c628trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b750009db7af200025b2eb750000da7e5d4000369c055264eda7af0c000120c0550000483adea00279b805aa64ee6ee60c000120c000264e483
noncomputable def c628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3949893521006) c628trl c628trr
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3949933046769) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x99264e025b27240048000), (unpackWindows 11 3 5 0x17af0b5e5798af2f7adcb5bf2f5adea02d40028000), c628t⟩
theorem c628tll_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tll.values = true := by
  decide +kernel
theorem c628tlr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tlr.values = true := by
  decide +kernel
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254377364137) c628tll c628tlr (by decide +kernel) c628tll_closed c628tlr_closed
theorem c628trl_closed : every (GhostNGram.checkLocal c628M c628S 2) c628trl.values = true := by
  decide +kernel
theorem c628trr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628trr.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3949893521006) c628trl c628trr (by decide +kernel) c628trl_closed c628trr_closed
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3949933046769) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 22797517207
noncomputable def c629tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c40310cc40f1f300fc000000c03303fc0
noncomputable def c629tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330bccd3008f02fc340cdffc430d3c34ccd
noncomputable def c629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c629tll c629tlr
noncomputable def c629trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3cc033c0cc333fc3bcce303bc0e3c3bfce
noncomputable def c629trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcf3ffcff0fff0fc33f00ff03f30ff33f
noncomputable def c629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c629trl c629trr
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c629t⟩
theorem c629tll_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tll.values = true := by
  decide +kernel
theorem c629tlr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tlr.values = true := by
  decide +kernel
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c629tll c629tlr (by decide +kernel) c629tll_closed c629tlr_closed
theorem c629trl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629trl.values = true := by
  decide +kernel
theorem c629trr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629trr.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c629trl c629trr (by decide +kernel) c629trl_closed c629trr_closed
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 22807117207
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3308c023c0830d0034c0d3c34cf10cc40f13f000000300cc000c4ff1
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3fc03fc3cf3f3c0ff033ff38033fc38c0ef038f0ef33b333
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 22810317207
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xe3308fc2300830d0008f0233c40310cc4cc000000c03f00ff1
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ffcfcf333c3cf03fc0cffce00cff0ef038f0ef338333
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 22813517207
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0e3308fc2300830d0334f0233c40310cc4cc000000c03f00ff1
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffccff03f30fcf3fc3cc333cccc033f33bfcec0cf3f3
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 22819917207
noncomputable def c633tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc00c303f0c003303f30000003f000ff00000c0
noncomputable def c633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc34fc0d00c343cf1000c403310c3c4f00d
noncomputable def c633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261312) c633tll c633tlr
noncomputable def c633trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300ccfc3e3ccf83cc20c0083c020c308f03e
noncomputable def c633trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfccc3f0f0fcc03f330cc033330ccc303f
noncomputable def c633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c633trl c633trr
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c633t⟩
theorem c633tll_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tll.values = true := by
  decide +kernel
theorem c633tlr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tlr.values = true := by
  decide +kernel
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261312) c633tll c633tlr (by decide +kernel) c633tll_closed c633tlr_closed
theorem c633trl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trl.values = true := by
  decide +kernel
theorem c633trr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trr.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c633trl c633trr (by decide +kernel) c633trl_closed c633trr_closed
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 22823117207
noncomputable def c634tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c7f31f0c433103c4fc0ff00cc000000c0f300031
noncomputable def c634tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf008f02f337fcd300bf0d033430dffc7c0d3c34ccd
noncomputable def c634tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c634tll c634tlr
noncomputable def c634trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30330ccfffefcfbcfe00ccc3ef0f8fc2330bcc2ff08f3e
noncomputable def c634trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffccfcf3ffcfcc3ff0fc03fc3cf3f3c0fc33f
noncomputable def c634tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c634trl c634trr
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c634t⟩
theorem c634tll_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tll.values = true := by
  decide +kernel
theorem c634tlr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tlr.values = true := by
  decide +kernel
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c634tll c634tlr (by decide +kernel) c634tll_closed c634tlr_closed
theorem c634trl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634trl.values = true := by
  decide +kernel
theorem c634trr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634trr.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c634trl c634trr (by decide +kernel) c634trl_closed c634trr_closed
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 22826317207
noncomputable def c635tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4ff10cc40f133c4fc0ff00cc000000c0f300031
noncomputable def c635tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f023308c02f008f020334ccd0c34f0dfc37ccd
noncomputable def c635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c635tll c635tlr
noncomputable def c635trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf333fff8033c0ccf3efcf8c3e3f0bfc2f0fbcfe
noncomputable def c635trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff33f3cfff3f30ffc3fcfcc03fc0fc33f
noncomputable def c635tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c635trl c635trr
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c635t⟩
theorem c635tll_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tll.values = true := by
  decide +kernel
theorem c635tlr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tlr.values = true := by
  decide +kernel
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c635tll c635tlr (by decide +kernel) c635tll_closed c635tlr_closed
theorem c635trl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635trl.values = true := by
  decide +kernel
theorem c635trr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635trr.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c635trl c635trr (by decide +kernel) c635trl_closed c635trr_closed
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 22839117207
noncomputable def c636tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c433103c4fc000000c03300031
noncomputable def c636tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08f023308fcd0c340cd3334c02
noncomputable def c636tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c636tll c636tlr
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3ff03fc3cf3f30cfc33300cf033f3fbc3e3cfbf3efffb333
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636tll_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tll.values = true := by
  decide +kernel
theorem c636tlr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tlr.values = true := by
  decide +kernel
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c636tll c636tlr (by decide +kernel) c636tll_closed c636tlr_closed
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 22842317207
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f83c23f08f020c34c0233083f10cc4cf13f000000300cc000c4ff1
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff33fcfcf03f03ff33300cf0333ff8cfef3f83fefffb0f3
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 22845517207
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3e3308fc2300830d0f34f0233c40310cc4cc000000c03f00ff1
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffcfffc3ff03fccfccffc3cc333cccc033f3fbffec0cf3f3
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 24064717207
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330830d3008f023f0003100000c03300331
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f300cf033cccf3f3
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 25344717367
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf023308c020cc430d0c08fc00f30cc000000c00f00031
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fcfccff3ccff0f333cf33300cf03303cc3f3
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 25344717567
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf08fc23c0830d3008cc200c4fc00ff0cc000000c00f00331
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0ff33fc3fc3f3cfcf0f3c0cf33333ccff3
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 1024733207
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x300b03300c4000330033d
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 1027941207
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc02f03bf3d0cf4f3d3008cf130c7c31f300000c000cc000c7cf1
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 1031141207
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b033fcf733d3cf4c02f3c703133c7cc00000cc000c433d
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 2314341207
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc4cf10cc73313cc7cc000c70c000000c03303031
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00ff30bc0e00cf0023008f3d0cf733dfcf4cc2
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 15114341207
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc4cf1ccc4c310cc4f3100c4cc0f3000c00000c00c303031
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf03ff038cc2f308033300bf3dc00b33dc0f433d3cf7c02
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 1037541207
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b0333cf7f3d3008cf1f3c7cc00000cc000c433d
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 1043941227
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31f03003130c7cc000030003300c0c
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02f03bf3df3c433d3cf4c02
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 1043941247
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0cc33dccf4c0200c70310000cc03030cf1
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 1043941287
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330cf4c02f0380310000cc03030cf1
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 1043941327
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc33d300bc0e30300310000cc00030cf1
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 1043941347
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c4c31f0c4cf13033c0c0000cc0f300031
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033300bc02f038f3d30f7c3d0cf7f3d
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 1043941367
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc02003bc0e00c4cf10000cc0303033d
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 1043941427
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0f0031f0c7cc00003c003300c3c
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033300bc02f038f3d30f7c3d0cf7f3d
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 1043941447
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc02f03bf3d0cf4f3d3008cf100c7c3130f00003303cc0f0f3cf1
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 1043941467
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f00bc0efcf433d3cf4c0233c7c3c00c7cc00000cc030f3cf1
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 1043941547
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c3133c7cf130f3c3c0000cc0f300031
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc02f00bc0e03f4cfd0cf4f3dfcf7cfd
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 1043941567
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf403133c4ff13f00c3c00003003300f3c
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f3033bcce3c0bc0efc3bfce
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 1047141207
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc02f03bf3d0cf4f3d3008c3d33c7cf100c40003303cc0f0c7c3d
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 2330341207
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333df3c433dfcc73313cc4cf1c0c7cc000c70c000000c03300331
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf00ff03b00e3038033f30bc02330b002fcf4002300800e
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 15130341207
noncomputable def c661tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7cc000c70c00000c000300cc0
noncomputable def c661tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f7cf100f7f310cc73313cc4cf1
noncomputable def c661tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c661tll c661tlr
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc033c0ccc0e003b00ef038cc2300bc02000b33d3cf7f3dc00bcc2
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c661t⟩
theorem c661tll_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tll.values = true := by
  decide +kernel
theorem c661tlr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tlr.values = true := by
  decide +kernel
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c661tll c661tlr (by decide +kernel) c661tll_closed c661tlr_closed
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 2333541207
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf130c7c3133c7cc000030003300031
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033303fc023cf7f3d300bc0e
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 4893541207
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c433dfcc73313cc4cf1c0c7cc000c70c000000c03300331
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03f033f038033c03cc0233080023cf7f3dc00bcc2
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 11293541207
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc0cf00ff038cc200380330cf433133c4cc000000c000c4c02
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 15133541207
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0c4cf1f3c7cc00003c003300031
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff03b03330fcc020cf4f3dfcf7c02
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 24093541207
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0bc0e3c0833d3008cc233c40310cc4cc000000c03f00ff1
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffccff03f30fcf3fc3cc333cccffce033bccec0cf3f3
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 1059941207
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7c3133c7cc00003c003300031
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02f0fbf3df0f433d3cf4c02
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 1063141207
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fb0333008f3dfcf7c02f3c7c3133c7cc00000cc000c433d
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 1066341207
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ec0ccc023cf7f3df008cf1f3c7cc00000cc000c433d
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 1069541227
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f330031c0c700c0000cc0f300ccc
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3ec0cff3d0cf733d3cf4c02
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 1069541247
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c703130c4cf13333ccc0000cc0f300031
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f00bc3ec0cff3d0cf733d3cf4c02
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 1069541267
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7ccc00c703103330cc0000cc0f300ccc
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3ec0ccc33300803eccf4f3dfcf703e
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 1069541327
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf008033d0c00830f13ff3000310f3c4fccc0fc30f0cc0303000000c3003cc00cc30f3cc
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3ff3cff3f3ffccff33333ccff0f3ff0cff033330ccff3e3f0f8f33e300ccc333
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 1069541347
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0fb033fcf433d3cf4c0233c7ccc00c7cc00000cc03333cf1
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 1069541427
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7cfc00c7c31f303c3c0003c003300cfc
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc02f0fb0333cf7f3d30f7c3d0cf4c02
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 1069541447
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c7c3133c4cfc0000cc0f303cfc
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3ec0ccc020cf4f3dfcf7c02
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 1069541467
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0fb033fcf433d3cf4c0233c7cfc00c7cc00000cc033f3cf1
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 1069541547
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf7c3133c7cf133f3cfc0000cc0f300031
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033f0ccc02f00bc3e0ff4ffdfcf4cfdf3f7ffd
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 1075941227
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fb0330cf733d3008031c0c700c0000cc03330cf1
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 1075941247
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c703130c4ccc0000cc0f303ccc
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033300bc02f0f8f3dc0f433dccf7f3d
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 1075941267
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc02c0fbc3e00c4cf10000cc0333033d
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 1075941327
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf403133c4ff10c30ccc0000cc03f00fcc
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3cfcfe3c0bc3efcfbffe
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 1075941347
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330cf4c02f0f80310000cc03330cf1
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 1075941427
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7cfc00c7c31f303c3c0003c003300cfc
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033300bc02f0f8f3d30f7c3d0cf7f3d
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 1075941447
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4031f0c4cfc0000cc0f303cfc
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02f0fbf3df0f433d3cf4c02
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 1075941467
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330cf4c02f0f80310000cc033f0cf1
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 1075941547
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf7c3133c7cf133f3cfc0000cc0f300031
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc02f00bc3e0ff4ffdfcf4cfdf3f7ffd
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 1079141207
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4cf1f3c40310000cc0f303c31
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02f0fbcfd3cf7f3d33f4c02
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 11325541207
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0bc3e3c0833d3008cc233c40310cc43c00000cc03f00ff1
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcfc33f00fcc3cccfc3cf33303cfffefcfbcfec0cf3f3
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 24125541207
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23f08ff10cf4c0200c43310000cc00f00cf1
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fff0ff33ff3ffc0cc3f3f3f83fefffb03f
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 2304749207
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc02330b033c0c433d0000cc000c733d
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 3584749207
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc02330b033c0c433d0000cc000c733d
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 4864749207
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc70310cc73313303cc000000c0c300031
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fcc200cf0330008c02ccf4f3dfcf4cc2
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 12544749247
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33c03cc02330b03300c403d0000cc0033033d
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 12544749367
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08cc20cf4c020c080cc00c43c00000cc03f00331
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcfcf00fcc3c0f3c3cf333c0ccc333ccc3f3
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 12544749447
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf403130f7c3d03f0cfc0000cc0f303cfc
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc0ccc33f0cccc2fcf4c02f00bcc2
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 12544749567
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c23f08f020cf4c0233080fc00c4cc000000c03f00331
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33f0f3cfcf33330cc3333ccf00f
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 15104749207
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fcc020cf733d330b03100f4cc00000c0000c703d
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 16384749207
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffcc2c0cfc02fcf4c02330b33d30c433d00c40003303cc0c0c4f3d
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 17664749207
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc02330b033c0c433d0000cc000c733d
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 18944749247
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cf03f330b33d300b03300f4031c0c40cc0000cc0c33033d
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 18944749447
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c703130f40fc0000cc0f3030fc
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff30b03330cfc023cf7f3d3008cc2
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 22787949207
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf130c7c3133c7cc000030003300031
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff30bc0ec0cfc023cf7f3d3008cc2
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 22819949207
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33c7cf130f7cc00003c003300031
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff30bc3ec0cfc023cf7f3d3008cc2
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 25344749367
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3020cc433d30083cc0000cc00f00031
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3fcf03fc3fccf33f0b03303cc3f3
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 25344749567
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0833d3008cc20ff00310000cc00f00331
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcff3c0cccf30fcf03f
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 1024757227
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc33d300b03303303cc0000cc00030031
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 2304757247
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c7c31ff30031c0c43cccf30cc00003000f300fcc
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3303fc02c0cccf303f70fdccf4f3dfcf4c02
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 3584757247
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3303cc02ccf40fdc0cc031c0c43cc0000cc0cf3033d
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 4864757247
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf4f31fcc433100c7031ccc4fcc0f333cc330000003030c0f303fcc
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0ff3cf00fc0cfcc200cccf33008002c0080fd3cf7f3dc3f4cc2
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 8704757247
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3303c0fd300b0330f300310000cc0003033d
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 15104757247
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303100f43cccf3003103330cc0003c003300ccc
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc33f0cccf303f4c0230f433dccf7033
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 16384757247
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c310cf7fcc00c70310f333cc0000cc0f300fcc
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff03333cfcf3c3f4c023cf7f3d03f7c02
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 17664757247
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf7fcc00c70310f333cc0000cc0f300fcc
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff03333cfcf3c3f4c023cf7f3d03f7c02
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 22784757247
noncomputable def c715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc02c0cccf300c433d0000cc00f300fd
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c715t⟩
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  decide +kernel
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 1031157267
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333cc0ce300800ec0cc03100f40cc0000cc00f3033d
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 1043957267
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080310cf4fc0000030033003cc
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf3cfcf33303383cec0cf0f3
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 1063157267
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3130f40313f33fccc0c7ccc0f33cc00000cc033333cc
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c3fb033f0cfc02c0fbf3dccf4f3d30080fe
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 1066357267
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf7fcc00c70310f333cc0000cc0f300fcc
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf0fec0cccf3f008c3e3cf7f3d30080fe
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 3584757287
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033cc33300b03333cc03100f40cc0000cc00f3033d
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 16384757287
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3130f40313f33fccc0c7ccc0f33cc00000cc033333cc
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff33cfcf3c0ffc02c0cff3dccf4f3d300bc33
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 1024757327
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cf3f3ccccf02c0cf0f30cf43cc00c4cc000003003f00c02
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 3584757347
noncomputable def c723tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73cc3f33fcc03330cc0000cc0f3003cc
noncomputable def c723tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf433dccf4f3dfcc403d0cc73313cc703d
noncomputable def c723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c723tll c723tlr
noncomputable def c723trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccfc2ff0b0333008cc2c3f43fdcff7cc2
noncomputable def c723trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfc33cccfcf3f00ff3ccff3ffccc0f
noncomputable def c723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c723trl c723trr
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c723t⟩
theorem c723tll_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tll.values = true := by
  decide +kernel
theorem c723tlr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tlr.values = true := by
  decide +kernel
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c723tll c723tlr (by decide +kernel) c723tll_closed c723tlr_closed
theorem c723trl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723trl.values = true := by
  decide +kernel
theorem c723trr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723trr.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c723trl c723trr (by decide +kernel) c723trl_closed c723trr_closed
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 16384757347
noncomputable def c724tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c73cc3f33fcc3333ccc0000cc0f3003cc
noncomputable def c724tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf7c3d0cf733d3cc7f31f0c4331ccc4c3d
noncomputable def c724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c724tll c724tlr
noncomputable def c724trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc2c0cccc2f308fc2fff4c0233f7cfd3ff7c02
noncomputable def c724trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffff0fff3ff3ffffcf03f33cfcf33fcfc3f
noncomputable def c724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c724trl c724trr
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c724t⟩
theorem c724tll_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tll.values = true := by
  decide +kernel
theorem c724tlr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tlr.values = true := by
  decide +kernel
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c724tll c724tlr (by decide +kernel) c724tll_closed c724tlr_closed
theorem c724trl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724trl.values = true := by
  decide +kernel
theorem c724trr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724trr.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c724trl c724trr (by decide +kernel) c724trl_closed c724trr_closed
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part053
