import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c179M : Machine 4 := unpackMachine4 2367047297
noncomputable def c179tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20f800096a8c5a000254d00006ebd91c01e00025aa00f800096a801e000014320f8000050c000000006020ac00001800001baa46000786ea950c
noncomputable def c179tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x82b1baf5b620ac25bbb5404b096eed5212c25bbb5403e1baf64f20f86ebd93c83e1baf54d00006ebd93c01e1baf64f31686ebd93c
noncomputable def c179tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66688111924) c179tlll c179tllr
noncomputable def c179tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f050003de1b414000f785f07812ddc1b41e04b7704f050003de1000e04b7704007812ddc184b1baf5b6000000032810001548ca04f07812ddc1
noncomputable def c179tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e001edea8000006538200009194e0800025bba9e3c255eb7785f0957adde17c155eb7786d0557adde100255eb7786d0957adde1
noncomputable def c179tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032226266593) c179tlrl c179tlrr
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80646756056) c179tll c179tlr
noncomputable def c179trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20f825bbabec5a096eeaf800025bbabe01e096eeaf80f825bbabe03e1d6edeaa0f875bb7aa83e001edeab168007b7aa01e1d6edeab16875bb7aa
noncomputable def c179trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb414000309c0003775483000e000e05c003d523817c5a1d6edf28f05000048301e1d6edf280f875bb7ca83e1d6edf29f050000483
noncomputable def c179trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 123451338) c179trll c179trlr
noncomputable def c179trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb41e000e1be58b3775ec33c1e000e1bdf07800386f7c1eddd7b0ed07b775ec3000eddd7b0c007b775ec33c1eddd7b0d58b3775ec3
noncomputable def c179trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb424ddd71dc0093775c773c24ddd71ddf093775c777c1f5eb61bed07d7ad86f962c04b61bc007d7ad86f3c1f5eb61bdf053775c77
noncomputable def c179trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1480422774895) c179trrl c179trrr
noncomputable def c179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032192482343) c179trl c179trr
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66572498858) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x375ea5bb6eeb5eb4096eea90013548c0018000), (unpackWindows 22 3 5 0x212c025882b12c5958b5a127c24784800962d083e007c00785a0f7c1e783c007da0a7c1478280038000), c179t⟩
theorem c179tlll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlll.values = true := by
  decide +kernel
theorem c179tllr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tllr.values = true := by
  decide +kernel
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66688111924) c179tlll c179tllr (by decide +kernel) c179tlll_closed c179tllr_closed
theorem c179tlrl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlrl.values = true := by
  decide +kernel
theorem c179tlrr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlrr.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032226266593) c179tlrl c179tlrr (by decide +kernel) c179tlrl_closed c179tlrr_closed
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80646756056) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179trll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trll.values = true := by
  decide +kernel
theorem c179trlr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trlr.values = true := by
  decide +kernel
theorem c179trl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 123451338) c179trll c179trlr (by decide +kernel) c179trll_closed c179trlr_closed
theorem c179trrl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trrl.values = true := by
  decide +kernel
theorem c179trrr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trrr.values = true := by
  decide +kernel
theorem c179trr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1480422774895) c179trrl c179trrr (by decide +kernel) c179trrl_closed c179trrr_closed
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032192482343) c179trl c179trr (by decide +kernel) c179trl_closed c179trr_closed
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66572498858) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 2370247297
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff2ffc8033c3c43f200c300c03c73f2
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 2456647297
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3c2f3bb9000f3bceee40038ef0bb900010bc0a040004ef0281000e3bceee40775e179c001dd79de700077000050c00000000601cda000018001dc01de7000000003281
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf3bc1c5cee68000a27000e000dc5c0038ef0717000f0bc1c5c07700096aa01dc01de0d80005e1781e00000194e080005e05382000179de078ee50000483
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023947062225) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x179def0b80779de70bcc779cef085e03bc00018000), (unpackWindows 4 3 5 0x1dc77340038000), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023947062225) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 2488647297
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x939a3bc6ee4ee68ef1bb96b9a3bc6ee400046f1281749d78de5100000003281000e3bc6ee40775e37944735c01de511d270077944749c0001430000000018073680000600077000050c01dc01de511cd75e37944
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5e3789e00000194e080005e253826b9a000ef464e946f1bb93b9a000ef464e68003bd13ba51bc6ee5ae6c6f1bb9939b1bc6ee4003c6f1bb96ba43bc6ee64e90ef1bb93b9b1bc6ee5ae946f1bb9
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024633805753) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3b9a000289c0038ef1717000f1bc5c5e4e50000483749d78ddb28ee50000483000e000dc5c0775e376ca735d78de2d9d275e378b6749c01de2d9d2700096aa01dc01de2d9cd700778b601dd78de2d9cd75e376ca
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x24e946f175f3ba51bc5d7dae946f175f6b9b1bc5d7e4e90ef175f3b9b1bc5d7e4e6c6f175f3ba43bc5d7dae68ef175f939a3bc5d7e4e9000375f3ba4000dd7dae9000375f3b9a3bc5d7dae90ef175f
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2535775537703) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31943857834) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f1b80778de23bc40018000), (unpackWindows 11 3 5 0x12749ae91dd2749ce6b807749cd6b9a77340038000), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024633805753) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2535775537703) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31943857834) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 2498247297
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8033cfcb0f10fc8ff2cf330cc0f3300c00c000c03300f1
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fff3003f3f3c3cc3f33fcc0cf
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 1282255337
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0cd0fcb00c00c0c3000300f1
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 1288671337
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cccf00380f20fc83ce33c403103c4c3000c3030c0300cd
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 1304671337
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc70ccc03330ccf30f30c3c0c3000c3030ccc33f0
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f38c0f3c3c3f200380cd33c4ff103c830e
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 1282279337
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2003c0f100c0c30c0300cd
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 1282295337
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03c40cd0fcb00c00c0c300cc330c
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 1346311337
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0cc83f2330c0f100c0c30c0300cd
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 1666311337
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3333c0cd0cc83f20c3330c00c0c30c0300f1
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 1730311337
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf3c0ccc30fc80320cc8c030c340f1003700c00c0c30cc300cd
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 1858311337
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccc03330cc3300f000c0c303cc03f0
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3f0c30f333c3f20fc40cd0cc8cc3
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 1986311337
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccccf03343320fc8c0cf03000c00c0c30c0300f1
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 2306311337
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc330f3000c0c300cc300c
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333c3f203c40cd0cc8cf3
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 2370311337
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333c3f20f3433233cc0f1c3333ccc03003030c0f30cc300cd
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 2498311337
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf0f3c3f2033433233cf30c033033000c0c30c0300f1
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 1346319337
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c303333c0cd03c43f10fcb0ccc03330c03c003030c0f300fc33cc
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 1410319337
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f20c0c0f100c0c30c0300cd
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 1538319337
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c303030c00f03c40cd00c0c30c0303f2
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 1666319337
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03343f20c0f30c00c0c30c0300f1
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 1858319337
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f2000c303cc300f100c0c30c0300cd
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 1986319337
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c333333c3cd03c40cd0fcb0ccc03330c33c003030c0f303fc33cc
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 2306319337
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0cccccf03340f10fc43f2c33300ccc30f3000c0c3003c33cc
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 2370319337
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03343f20ccf30c00c0c30c0300f1
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 2498319337
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf0ccc0cd0fc80f3cf3330cc330f3000c0c30c0300f1
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 1282335337
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03c40fd0fcb00c00c0c300030c0c
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 1311143337
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc40f1c3333ccf0c43f0c030f3000c0c3003c330c
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ccce3f3830f3cf40fd0fc7ff130f43f2
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 1343143337
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c7f31c3303cccf3300ccc3033000c0c303cc00cc
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3ccfe3ff8ccf3cf40fdf3c7ff130f43f2
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 1288751337
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f4cf1f3c70fd03c700cc0c4c3000c3030f0c30f1
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfff3b3ce3f3bc0ff03bff2303b3f2f3c83f23fc83ce
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1311151337
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc8c0e003c0f100c0c30c0300fd
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1343151337
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f230f80cfc0300f100c0c3000300fd
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 1288759337
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f333c0fd0fc83cec0300f100c303030c0cf1
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 1304759337
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cccf333f0c03330cccc0f3000c303030c30f0
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3ce303cf0f03f40f203c4cf13fc43f2
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 1320759337
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c4cf1f3c7c3000c303030c300c
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0ff03cffef3f43f20ffbffe
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1282375337
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03f40f10fc43f2c33300ccc30f3000c0c300fc33cc
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 1282383337
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c0fd03c43f10fcb30cc330f3000c0c30c0333cc
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 1282391337
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf03f43f2c03003030c00f1
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 1346399337
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333c0f103f43f2c03330c00c0c300cc00cc
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 1410399337
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f20f0c0f100c0c30c0300fd
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 1538399337
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f20f0c0cfc0300f100c0c3000300fd
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 1666399337
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fc80f103f43c3c33300ccc3033000c0c303cc33cc
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 1858399337
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccf000c0fd0fc8303cf3330cc330f3000c0c30c0300f1
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 1986399337
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333c0f103f43f20c3330c00c0c30c030ccc
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 2050399337
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf0f3c3f203f4cfd0fcf30c033033000c0c30c0300f1
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 2178399337
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f20fcc0f100c0c30c0300fd
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 2306399337
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf03f40f10fc43f2c33300ccc30f3000c0c300fc33cc
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 2370399337
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fc83f103f43f3cf3330cc330f3000c0c30c0300f1
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 2434399337
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f203c40fd0fcf30cc330f3000c0c30c0333cc
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 2498399337
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f203c40fd0fcf30cc330f3000c0c30c0333cc
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 1419847357
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2f3c83f200c8cf1f3c4cf203c4c31f0c700c00c3030c0c70f1
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfff3b3ce3f38c03f33b0ce333b00effc800e03383ce
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 1675847357
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4c3103c700c00c30300030031
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc03303c0ce03c83f200383ce
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 2059847357
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc80320fcb3f2f0c40f100c300c30c70f1
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff338c33333f0ce003b00e0338cce
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 2315847357
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c4f3103c4c310f333cc0cc40ccc03330cc3c0030c0c3330cfc30cc
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333cff33ccccf3303c3ce0c380ce0fc80320cc80f20038c33
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 1301447357
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03c43f2033b30c00c0330c030c31
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 1304647357
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310cc730cc3333ccc3c33f000c3030ccc300c
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3ce303cf0f03c83f203c4cf13fc40ce
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 1691847357
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc313cc73cccc330cc00c73f0c03333000c3030c3c030c
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f330cfc33c3c3f2033833233c4ff103c83ce
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 2331847357
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3313cc73ccc3303cc30c73f0c03333000c3030c3c330c
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f33ccff33c3c3f2033833233c4ff103c83ce
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 1695047357
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc80ce0c0cc3100c300ccc300f1
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1759047357
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f31c3333cc00c73f0c03333000c3030c3c330c
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c303303cf0f0fc80ce33c4ff103c83ce
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 2335047357
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0cccccf0fc80f10fc40ce30c70cccf3300c00c00f0cc30f31
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 2399047357
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc80ce0cccc3100c300ccc300f1
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 1451847357
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf233c7cf1f0c8c31f0c700c00c3030c0c40f1
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f333cffefffbc0333fbcfe30fbc3e03f83fe
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 2091847357
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0ccccf33fbc3e03fbcfe0fc80f1f0c8c3100c300cf0c4c3e
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 1333447357
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fc80f10fc40fe30c70cccf3300c00c03f0cc30f31
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 1336647357
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f203c43f103fb3cc30c730c00c300cc330f31
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 1727047357
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03f80f10fc83c330c70cccf3300c00c0330cc30f31
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 1791047357
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f31c3333cc30c73f0c03333000c3030c3c330c
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3c3303cf0f0fc80fe33c4ff103c83fe
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 2367047357
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf0fc80f10fc40fe30c70cccf3300c00c03f0cc30f31
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 2431047357
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03f83f10fc83f33cc73cc30c730c00c300cc3300f1
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1365447377
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03000cc030c0cccc30f000c30300cc33f0
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf1f3c70cccc30f0cfc333cc
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3800e303bc0e3ccbf3200c8c32f0c83f2
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff30ffc3333cf03ff38c03f00ff03
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 1397447377
noncomputable def c251tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c251tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf1cf30fcc3333ccc0f33fcc
noncomputable def c251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c251tll c251tlr
noncomputable def c251trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf83f20cf8f3e0cc8f32ffc4c32f0cbf32
noncomputable def c251trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cfc3ff0cccffc0ccc33ffbffef00fcc3
noncomputable def c251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c251trl c251trr
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c251t⟩
theorem c251tll_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tll.values = true := by
  decide +kernel
theorem c251tlr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tlr.values = true := by
  decide +kernel
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c251tll c251tlr (by decide +kernel) c251tll_closed c251tlr_closed
theorem c251trl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251trl.values = true := by
  decide +kernel
theorem c251trr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251trr.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c251trl c251trr (by decide +kernel) c251trl_closed c251trr_closed
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 1419847377
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2f0c803230c8cf233c40f1c3c700c00c3030c0c7cf1
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff00ffce300fc0fcf3b0ce0f3800e3fcbff20338fce
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 1423047377
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2f0c8cf2c0cbcf100c8c32c3c703103c400c00c3030c030cf1
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033fc03f03f0cfff3b3ce3f3bff2cfc8ff20f38c03
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 1429447377
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xfb66650ac93eee000f2e4fbbe64bcb90000000ca04003af3286c3ed80000a040004243281dddcbcc97000774a1240cdddc3cc97000004a1218000000000603777000018001dc00010300038f3286c
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1f7284988cfbbe650757000f090dc5cfbb8000717000e000dc5c07d800062301f601e65780038008dba000f09236e807d8005bb200012194e08000665091e01f72856ec807dc97995e
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24bc80795e643cca5096650cc97090c0018000), (unpackWindows 4 3 5 0x1f67ddc0038000), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 1451847377
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbcf130cbc32c0c40f100c3030c030cf1
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fffef00fc0ff3f83fe0fcbc3e33f8ffe
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 1455047377
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233c7cf130cb03100c3030c0300f1
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff00fc0f333cffef3c83f20ffbffe
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 1474247377
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff00cccfffcb3f23fc8c03f0cb03230c80f100c300cc3c43f2
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 1538247377
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff00cccf000cff2ffcb0030fc8c32f0c80f100c300cc3c73f2
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 1679047377
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c00e000fc0303c4c3200c300c30303f2
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 1685447377
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc800ef00c0f100c300c3030c32
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 1688647377
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf10cc40f1cf30f0cc33003130333f0c03333000c3030c3c330c
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303fcc3ff0cf0ff00c00e0f380f230c8f320fcbf03
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 1695047377
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c00e000fc0303c4c3200c300c30303f2
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 1717447377
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc70cccf300f1303330c00c00f0c030f0c
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff30ffc3333fc033cc83f200fbf03
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 1720647377
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc803ef00c0f100c300c3030c32
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 1727047377
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333fc030fc803efc0f30c03c700c00c03303030c32
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 1730271377
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8c0df034032c3c400d00c300c03c700d
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300fc03333cff2f0c83f2cfcbff2
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 1730295377
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cccf30c83f2300c00d303700c00c000c03c4032
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 1730319377
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcbc03003cc0d00c300c03c4c32
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 1730351377
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc320fcbc0330f7c3d00c300c03c4c32
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 1730359377
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2f00cc3d00c300c03c4c32
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 1730375377
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3d03c43f130f40ccc33300c00c00f0cc333cc
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcc33f0ffc3f00ff030cc8f320fc8cc3
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 1730383377
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d03c43f130f70cc00c300ccc333cc
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff30ffc3333fc0330c8f320fcbf03
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 1813447377
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cccf0038c0e300c03230cb00c00c000c03c43f2
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 1845447377
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8f3203c43f130c80ccc33300c00c00f0cc333cc
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcc33f0ffc3f00ff0330f833e3cf8cc3
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 1877447377
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf1cc330cccf330f0cfc033000c3030ccc300c
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfff0cc0f3c3fc03fc0c3f230c8f320f3bcc3
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 1880647377
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf13fc4331c3333cc03c73f0c03333000c3030c3c330c
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfff0cc0f3c3fc03fc0c3f23cc80f20f3bcc3
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 1909447377
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf10fc70cccf300f10fc33f000c3030c3c300c
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ffc3303cf0f0ffbc0330c8f320fcbcc3
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 1912647377
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc73cc03c4cf1cfc300c00c3030c3c30cc
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccff00fcc33cc83f20ffbfc3
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 1986255377
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33333cc32f0c83f203c4ccd00c3c30c033ccd
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 1986279377
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf3340f100c3c30c0330f1
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fff20fcb3f23fcbc33
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 2053447377
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33333c3f2333bcce03c4c3200c300cf0c7c32
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 2059847377
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f200c8c32f0c80f100c300cf0c70f1
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cfc33333ccce3fcbff2c03bcce
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 2063047377
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c32f0c80f100c300cf0c70f1
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fcce3fcbff2333bc33
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 2069447377
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f1fc3c7fcf1ffcc7fc31fccc400f10fc30330c33c30cc0c000c0c00c30c33f031
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf3ccccf0333f0ccff333cf38f0ce3f33803f20c0c83c3203038ffce
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 2075847377
noncomputable def c285tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc4ff313f0c7fc313ccc4cf0c3c0c4cc0c000c0c00c30c33f031
noncomputable def c285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c80c323ffc7fff1000cbfcf13cfc7f0f1003c4f0f13f3c7f3f1
noncomputable def c285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c285tll c285tlr
noncomputable def c285trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf38f3ce3c3383cce3f3380f0e0fc38030e00fc80c0e0cc3830ce
noncomputable def c285trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cf3330fcccff330f0ccfc333ff3830333c0cc3333
noncomputable def c285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c285trl c285trr
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c285t⟩
theorem c285tll_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tll.values = true := by
  decide +kernel
theorem c285tlr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tlr.values = true := by
  decide +kernel
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c285tll c285tlr (by decide +kernel) c285tll_closed c285tlr_closed
theorem c285trl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trl.values = true := by
  decide +kernel
theorem c285trr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trr.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c285trl c285trr (by decide +kernel) c285trl_closed c285trr_closed
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 2079047377
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf03ccc330f03f3803f23c338f0330ffc400f10cfc4c00c000c0c0f0fc0c43032
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 2091847377
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccccff0f8cfef3f8c32f0cbc3100c300c03c43f2
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 2095047377
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233c7cf130cbc3100c3030c0300f1
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cfc0f333cffe33fbcfe0ffbffe
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 2114247377
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2f0ccc3200c300c03c7c32
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 2178247377
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2f0ccc3200c300c03c7c32
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 2312647377
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc830ef0cc0f100c300c3330c32
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 2319047377
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8fcc03c43f1c330ccc00c03f0c0333cc
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fcfff3333c0f30fc830ef0cfcf3
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 2325447377
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33333c3f20c3bc3333300f100c300ccc30c32
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 2328647377
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf10cc40f13f30ccccf30031cc333f0c03333000c3030c3c30cc
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303fcf3ffccf0ff0cc30e0f380f230c8f320fcbf33
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 2335047377
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc73cc3f300f1cc330cc00c00f0c030ccc
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fcf3ffccccf00cfc333cc83f20c3bf33
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 2357447377
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc73cc3f300f1cc330cc00c00f0c030ccc
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333fc333cc83f20cfbf33
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 2360647377
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33333c3f20cfbc3333300f100c300ccc30c32
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 2367047377
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc73cc3f300f1cc330cc00c03f0c030ccc
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fcf3ffccccff0cff333cc83f20cf80f3
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 2370255377
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2f0ccccd00c300c03c4c32
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 2370279377
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333fff2cfc8ff2f0cfc32f334c32c3c4030c0300f133343f2
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 2370295377
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cf33fcccc3330c83f2f0ccccd03c40cd0c300300cc300ccc30032
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 2370319377
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdcf300f10fc700c00c00f00fc30cc
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffcc30f333fc3330c8f320fcbcf3
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 2370375377
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40f10fc4cfdc3303cc00c03f0c0333cc
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cff3ffccccff0cccf30cc8f320fcbcf3
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 2370383377
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f133f73cc00c300cc3300f1
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fff3333fc3330c8f320fcbcf3
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 2370399377
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff4c320fc4cfd0ff43cccf300cc00c300cc3300f1
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cff3ffccccf33cfcf33cc83f2f0cc3f3
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 2453447377
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cf33fcccc330338ccef0ccc3203c40320c300300cc300ccc303f2
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 2485447377
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc80f10fc4c32c3303cc00c03f0c0333cc
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cff3ffccccff0cccf333f83fe3ffbcf3
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 2498247377
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fcbc3303c4030c030c32
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 1365447397
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cccfc300ccc3333000c30300cc30f0
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf300cf03333c3f203c4cf13fc43ce
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 1368647397
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33103c730cc3333ccc3c33f000c3030ccc300c
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf0f38c033fc40f20fc8f03
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 1397447397
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c0330cccf303f000c3030c3c33f0
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf03333c3fe0fc4ff10fc8c03
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 1400647397
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c70cccf333f000c3030c3c300c
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf03333c3fe0fc4ff10fc8c03
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 1419847397
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc8cf2f3c4032f3c80f1c3c700c00c3030c0c4cf1
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc03ff38c03f03c3cecf380ceffc800ec338fce
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 1429447397
noncomputable def c314tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3300c0c3330cccc30f000c30300cc33f0
noncomputable def c314tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc70f133c7cf10cc7331cf30031c0c40f1
noncomputable def c314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c314tll c314tlr
noncomputable def c314trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300c3ce3f3bfce0fc8ff203c8cf2f3cbff2
noncomputable def c314trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf303fc0f3c0ff03003cf0f
noncomputable def c314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c314trl c314trr
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c314t⟩
theorem c314tll_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tll.values = true := by
  decide +kernel
theorem c314tlr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tlr.values = true := by
  decide +kernel
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c314tll c314tlr (by decide +kernel) c314tll_closed c314tlr_closed
theorem c314trl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trl.values = true := by
  decide +kernel
theorem c314trr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trr.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c314trl c314trr (by decide +kernel) c314trl_closed c314trr_closed
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 1435847397
noncomputable def c315tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc0c33c30c00cf0030cc0cf3cc3c3f0000c3c030f30c3cff0
noncomputable def c315tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf31003c4cc31f30c4cf31f3f30c031f0333ccccf0f33c031
noncomputable def c315tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249612) c315tlll c315tllr
noncomputable def c315tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff1fffc7c3f133fc7cff13f3c7fcf13c3c7f0f1f33c4c3f1
noncomputable def c315tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcbfcf200fc8f3f2fc3c83cf2030c830f23c3c8fcf2
noncomputable def c315tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c315tlrl c315tlrr
noncomputable def c315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c315tll c315tlr
noncomputable def c315trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc0e03c380c0e0f038fc0e0c038f00e3ffcbfff20003bf00e
noncomputable def c315trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00cffcefff3830033cf3bf3ce3fc3bff0e0cf383fce
noncomputable def c315trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c315trll c315trlr
noncomputable def c315trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00f3f03cff03ffc0cf00f3cc0ff3030f00cfc03ff00c3f03
noncomputable def c315trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3cf3cffcf3cffcffc33c3ccf3fc3fff0f0c33ffccf
noncomputable def c315trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261135) c315trrl c315trrr
noncomputable def c315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c315trl c315trr
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0xfcf0c0), c315t⟩
theorem c315tlll_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tlll.values = true := by
  decide +kernel
theorem c315tllr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tllr.values = true := by
  decide +kernel
theorem c315tll_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249612) c315tlll c315tllr (by decide +kernel) c315tlll_closed c315tllr_closed
theorem c315tlrl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tlrl.values = true := by
  decide +kernel
theorem c315tlrr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tlrr.values = true := by
  decide +kernel
theorem c315tlr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c315tlrl c315tlrr (by decide +kernel) c315tlrl_closed c315tlrr_closed
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c315tll c315tlr (by decide +kernel) c315tll_closed c315tlr_closed
theorem c315trll_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trll.values = true := by
  decide +kernel
theorem c315trlr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trlr.values = true := by
  decide +kernel
theorem c315trl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c315trll c315trlr (by decide +kernel) c315trll_closed c315trlr_closed
theorem c315trrl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trrl.values = true := by
  decide +kernel
theorem c315trrr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trrr.values = true := by
  decide +kernel
theorem c315trr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261135) c315trrl c315trrr (by decide +kernel) c315trrl_closed c315trrr_closed
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c315trl c315trr (by decide +kernel) c315trl_closed c315trr_closed
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 1451847397
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbcf1f0c8cf2c0c40f100c3030c030cf1
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc03f00fc0f0ff8ffef0f8cfef3fbffe
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 1461447397
noncomputable def c317tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3300cc3303ccc3c03f000c303003c33f0
noncomputable def c317tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c3c4cf1ff3303103c7cf1
noncomputable def c317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c317tll c317tlr
noncomputable def c317trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fffe300fc03ffc83fef3c83f23fc8ffe
noncomputable def c317trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0ffc0fc0f0c3ff0f
noncomputable def c317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c317trl c317trr
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c317t⟩
theorem c317tll_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tll.values = true := by
  decide +kernel
theorem c317tlr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tlr.values = true := by
  decide +kernel
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c317tll c317tlr (by decide +kernel) c317tll_closed c317tlr_closed
theorem c317trl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317trl.values = true := by
  decide +kernel
theorem c317trr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317trr.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c317trl c317trr (by decide +kernel) c317trl_closed c317trr_closed
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 1471047397
noncomputable def c318tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1303c4c03130f33c3ccf00c4c0ccf0330c00c000c3c030f003003cc
noncomputable def c318tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f203fc833f2fc3c803f23cfcbc3f10c3c803f13c3c7f0f130fc4f0f2
noncomputable def c318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c318tll c318tlr
noncomputable def c318trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf030fc0cf303fc00c3303fcc0ff3fe0c00c33fe3ffcbfff23cff8f003
noncomputable def c318trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3c0fcf3cf3ff3cf0ff3cf0cffc33ff00fffc0cf00f0c33c33cf
noncomputable def c318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65283) c318trl c318trr
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c318t⟩
theorem c318tll_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tll.values = true := by
  decide +kernel
theorem c318tlr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tlr.values = true := by
  decide +kernel
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c318tll c318tlr (by decide +kernel) c318tll_closed c318tlr_closed
theorem c318trl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trl.values = true := by
  decide +kernel
theorem c318trr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trr.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65283) c318trl c318trr (by decide +kernel) c318trl_closed c318trr_closed
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 1474247397
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc033fcbff2f00f0320fc80f100c300cc3c73f2
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 1538247397
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf300c003c00fc033fc83f2cfc80f100c300cc3c7ff2
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 1666247397
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c003300c0f100c000cc0303f2
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 1730255397
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8c0303c4030c03000d
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 1730271397
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2300c00d00c300c03c4032
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 1730295397
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8c0303c4030c03000d
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 1730311397
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2300c00d00c300c03c4032
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 1730335397
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf333c0fd0fc8c0330300f100c0c30c03003d
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 1730351397
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cccff0c83f2300cc3df0f40f100c300c00f4c32
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 1730359397
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8c0303c4030c03003d
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 1730375397
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf300c03d0fc8f0303c70cccf3300c00c00f0cc303f1
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 1730383397
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8c0303c4030c03003d
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 1813447397
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0038c0303c4030c0303f2
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
