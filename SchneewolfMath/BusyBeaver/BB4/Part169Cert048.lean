import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1949M : Machine 4 := unpackMachine4 1036773397
noncomputable def c1949tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040003923281ce5403eefc399500fbbf0572803eefc0002edbbba8549403eefc00006ef1180000000006000006dc9180000003edc5259500fbbf0
noncomputable def c1949tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x57280000e0a9ca000038292b87ddf3472ae1f77cd101540000e0b39c9f77ca9e6727ddf2a552c9f77ca90000ddde254aa91f77ca996727ddf2a55cc9f77ca9
noncomputable def c1949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98710145) c1949tll c1949tlr
noncomputable def c1949trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xce7203ed57b99c80fb55e0154ddde51952c80fb55e967203ed5780551f6ee2692b803ee8db2ae0000a1e000bb725438002eef150ee5380002878aae00fb6ba
noncomputable def c1949trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe538001f74c0551f6ddf3000a001f6ae4ae0007dd3cab8001f74d5ca0007e6e54947db79bb3950007e6e2aa5b6ed57a5950007e6ee654001f9b80001f6e483
noncomputable def c1949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1498005091678) c1949trl c1949trr
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6dbb01f6dddf7789f6e3edbb7240038000), (unpackWindows 17 3 5 0x729ccab925715ccf339ce732ce552cab942aa5ccab3954b2a549402a80028000), c1949t⟩
theorem c1949tll_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tll.values = true := by
  decide +kernel
theorem c1949tlr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tlr.values = true := by
  decide +kernel
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98710145) c1949tll c1949tlr (by decide +kernel) c1949tll_closed c1949tlr_closed
theorem c1949trl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949trl.values = true := by
  decide +kernel
theorem c1949trr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949trr.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1498005091678) c1949trl c1949trr (by decide +kernel) c1949trl_closed c1949trr_closed
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 1036781397
noncomputable def c1950tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe48ca040006ef1281e65403eefc15ca00fbbf00000000ca04b2500fbbf0965403eefc000000fb714000000006000006dc9180000bb6eeea339500fbbf0
noncomputable def c1950tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15ca0000382a7280000e0a4ae1f77cd1cab87ddf3440550000382ce727ddf2a799c9f77ca901647ddf2a4b2c9f77ca996727ddf2a55cc9f77ca9
noncomputable def c1950tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58161301) c1950tll c1950tlr
noncomputable def c1950trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe67203ed5795cc80fb55e2cb203ed57a59c80fb55ece7203ed57a4ae00fba362ab803edaeb94e0000a1e000bb72543b2ae0000a1e01547dbb898002b777946
noncomputable def c1950trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x394e0007dd301547db77cc0028007dab92b8001f74f2ae0007dd35728001f9b8b251f6de6e9654001f9bb3950007e6ee654001f9b80001f6e483
noncomputable def c1950tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24005817694) c1950trl c1950trr
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdb7603edbbb9f6e3edbb7240038000), (unpackWindows 17 3 5 0x729ccab925715ccf339ce732ce4b2cab940165ccab3954b2a2c9402a80028000), c1950t⟩
theorem c1950tll_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tll.values = true := by
  decide +kernel
theorem c1950tlr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tlr.values = true := by
  decide +kernel
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58161301) c1950tll c1950tlr (by decide +kernel) c1950tll_closed c1950tlr_closed
theorem c1950trl_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950trl.values = true := by
  decide +kernel
theorem c1950trr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950trr.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24005817694) c1950trl c1950trr (by decide +kernel) c1950trl_closed c1950trr_closed
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 1036789397
noncomputable def c1951tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xddde2540001d232810000e48ca055ca00fbbf0ce5403eefc399500fbbf00000000ca04b9500fbbf0015403eefc292500fbbf0000003edc500000000180000113a46000006dc9180000bb6eeea259500fbbf0
noncomputable def c1951tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6ef138257280000e0a9ca0000382cab87ddf344aae1f77cd192b87ddf3440550000382e6727ddf2a659c9f77ca9ce727ddf2a692c9f77ca9e5247ddf2a405c9f77ca92e727ddf2a55cc9f77ca9
noncomputable def c1951tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 704085161) c1951tll c1951tlr
noncomputable def c1951trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe67203ed57a59c80fb55ece7203ed57a92c80fb55e5728ddde51805c80fb55e2e7203ed57a4ae00fba360155789f8980551f6ee26e5380002878002c4e950e000bb72543b2ae0000a1e2ab9bbc6878aae00fb6ba
noncomputable def c1951trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x551f6ddf3cab8001f74f94e0007dd32ab8001f74c0001f6e483000a001f6ae4ae0007dd3a4947db79bb9950007e6e5728001f9ba5950007e6ee525b6ed578b950007e6ece54001f9b80005e27483
noncomputable def c1951tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1498005091678) c1951trl c1951trr
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1b6ec07db777dde27db8fb6edc989d3789c0038000), (unpackWindows 21 3 5 0x729ccab92570aae2b99e6739ce659c9739a4b202e55ca7292e6559caa595172aa49402a80028000), c1951t⟩
theorem c1951tll_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tll.values = true := by
  decide +kernel
theorem c1951tlr_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tlr.values = true := by
  decide +kernel
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 704085161) c1951tll c1951tlr (by decide +kernel) c1951tll_closed c1951tlr_closed
theorem c1951trl_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951trl.values = true := by
  decide +kernel
theorem c1951trr_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951trr.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1498005091678) c1951trl c1951trr (by decide +kernel) c1951trl_closed c1951trr_closed
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 1036797397
noncomputable def c1952tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x45232810000000ca040003923281e65403eefc259500fbbf0ce5403eefc15ca00fbbf0e49403eefc0002edbbba8015403eefc00005e29180000000006000006dc9180000003edc50b9500fbbf0
noncomputable def c1952tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29ca000038201540000e095ca000038292b87ddf3455cc9f77ca92ab87ddf3472ae1f77cd1ce727ddf2a4b9c9f77ca996727ddf2a405c9f77ca9000a7ddf2a55c91f77ca9e4b27ddf2a799c9f77ca9
noncomputable def c1952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58161301) c1952tll c1952tlr
noncomputable def c1952trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x399c80fb55e967203ed57b39c80fb55ee4b203ed578aae3777946017203ed578b9c80fb55e92b803ee8d80551f6ee260155bbc789b2ae0000a1e000bb725438002de2950ee5380002878aae00fb6ba
noncomputable def c1952trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x551f6ddf3cab8001f74f94e0007dd32ab8001f74c0006ef1483000a001f6ae4ae0007dd3e4947db79bb9950007e6e5728001f9ba5950007e6e5725b6ed578b950007e6ece54001f9b80001f6e483
noncomputable def c1952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1498005091678) c1952trl c1952trr
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x36dd80fb6eefbbc4fb71f6dbc53b7240038000), (unpackWindows 21 3 5 0x729ccab92570aae2b99e6739ce659c9739e4b202e55ca2b92e6559caa595172ae49402a80028000), c1952t⟩
theorem c1952tll_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tll.values = true := by
  decide +kernel
theorem c1952tlr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tlr.values = true := by
  decide +kernel
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58161301) c1952tll c1952tlr (by decide +kernel) c1952tll_closed c1952tlr_closed
theorem c1952trl_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952trl.values = true := by
  decide +kernel
theorem c1952trr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952trr.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1498005091678) c1952trl c1952trr (by decide +kernel) c1952trl_closed c1952trr_closed
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 1036709437
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff0fffcfcff033fc3cff00ffcfc3f030fc3c3f0f03c000c3f030fc0f003fc
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f30c3ccf30efcc3833f30c038c0f2f03cbf0cd003c4f0cd300c8330e
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 1036789437
noncomputable def c1954tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fcf0fc0f03c0c3f303f0000c3f03000fc0c3f0
noncomputable def c1954tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff103fc70ff133fc400f1c0ff0c3fcf0ff300f1
noncomputable def c1954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1954tll c1954tlr
noncomputable def c1954trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300e000c8c032c0038f0fdcffc4fff1fffc7f0fd
noncomputable def c1954trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f3003cf00f30c3ccf3cef033833ceccf3bf3ce
noncomputable def c1954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1954trl c1954trr
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1954t⟩
theorem c1954tll_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tll.values = true := by
  decide +kernel
theorem c1954tlr_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tlr.values = true := by
  decide +kernel
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1954tll c1954tlr (by decide +kernel) c1954tll_closed c1954tlr_closed
theorem c1954trl_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954trl.values = true := by
  decide +kernel
theorem c1954trr_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954trr.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1954trl c1954trr (by decide +kernel) c1954trl_closed c1954trr_closed
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 1036693457
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3f3c00c033c3cf03fc
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc0e33cf032f3c4ccdf334c0e
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 1036709457
noncomputable def c1956tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfb8ca040029ef3aa1455003de7a2b5400f79e80000000ca06a8d00f79c0015003de7a000000f7694000000006000001df71802a3403de700b5400f79e8
noncomputable def c1956tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b541ef3ae901500000e080541ef3ae92d507bceba51541ef3ae9456a7bcea86b5a9ef3aa12a2a7bcea86a8a9ef3aa12d6a7bcea840068007c5d
noncomputable def c1956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24325864097) c1956tll c1956tlr
noncomputable def c1956trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a8a80f744e2d6a03dd138a8d000783e016a03dd138a8a80f744e46a0000207aa8d000081e46a00000e08002800040e000a77dd03800000f8536
noncomputable def c1956trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8d0007bc3aa34001ef0c0028007ba3000003beead1a80007bc3ad50001f57805400efd5ead6a03dd138b540007d5e4550001f57800500077e2
noncomputable def c1956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192525526094) c1956trl c1956trr
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3644279751554) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1df701ee03bc0038000), (unpackWindows 15 3 5 0x15468a8d56b5456a5ad6a8a9515016a8d42b5422a82d5002a00028000), c1956t⟩
theorem c1956tll_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tll.values = true := by
  decide +kernel
theorem c1956tlr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tlr.values = true := by
  decide +kernel
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24325864097) c1956tll c1956tlr (by decide +kernel) c1956tll_closed c1956tlr_closed
theorem c1956trl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956trl.values = true := by
  decide +kernel
theorem c1956trr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956trr.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192525526094) c1956trl c1956trr (by decide +kernel) c1956trl_closed c1956trr_closed
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3644279751554) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 1036749457
noncomputable def c1957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c0c8c0ef0380f133f4ffc00c03fcfff3cfd
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1957t⟩
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  decide +kernel
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 1036789457
noncomputable def c1958tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c703fc30ff3c3fc30fc3c3f0000c003f0c0fc003fc
noncomputable def c1958tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f4fff1fffc430fdf3fc43ff103fc70ff133fc73ff1
noncomputable def c1958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1958tll c1958tlr
noncomputable def c1958trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f38c0cef033803ce0c03800ce300c8000ec003b00ce
noncomputable def c1958trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f3003cf00f30c3ccf3cef0f3833ceccf3bf3ce
noncomputable def c1958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1958trl c1958trr
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1958t⟩
theorem c1958tll_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tll.values = true := by
  decide +kernel
theorem c1958tlr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tlr.values = true := by
  decide +kernel
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1958tll c1958tlr (by decide +kernel) c1958tll_closed c1958tlr_closed
theorem c1958trl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trl.values = true := by
  decide +kernel
theorem c1958trr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trr.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1958trl c1958trr (by decide +kernel) c1958trl_closed c1958trr_closed
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 1036653477
noncomputable def c1959tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff0ff000c03f0cfc3ff0
noncomputable def c1959tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3fc7ff10f343f1fff00f1c3c73f1
noncomputable def c1959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1959tll c1959tlr
noncomputable def c1959trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce30380cec33800eff34032c0cb00e
noncomputable def c1959trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cffce0f3b3ce3f380f3
noncomputable def c1959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1959trl c1959trr
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1959t⟩
theorem c1959tll_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tll.values = true := by
  decide +kernel
theorem c1959tlr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tlr.values = true := by
  decide +kernel
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1959tll c1959tlr (by decide +kernel) c1959tll_closed c1959tlr_closed
theorem c1959trl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959trl.values = true := by
  decide +kernel
theorem c1959trr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959trr.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1959trl c1959trr (by decide +kernel) c1959trl_closed c1959trr_closed
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 1036693477
noncomputable def c1960tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281855003de782b5400f79e0001a03de7800004df7694000000006000005e6a180000003dda5310400f79e0
noncomputable def c1960tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800040e01500000e0918800003826e200000e0ab5a9ef3aa16e207bcea8710a9ef3aa1856a7bcea840001ef3535
noncomputable def c1960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81015425) c1960tll c1960tlr
noncomputable def c1960trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b5a80f744e6e2003dd13b10a80f744e856a03dd1380541ef37aa8230000207aa8c000081e037000020780dc1ef383e
noncomputable def c1960trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xdc0007bc3000b79bee8e08c0007bc3aa30001ef0c006de6fc5e8550001f17ab540007c5e001a001f1780028007ba3
noncomputable def c1960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3368328133726) c1960trl c1960trr
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770089998) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7b9ef3bcdf79a80038000), (unpackWindows 13 3 5 0x1b8aa310462b5ac2b5c42adc40006d6a8855188200028000), c1960t⟩
theorem c1960tll_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tll.values = true := by
  decide +kernel
theorem c1960tlr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tlr.values = true := by
  decide +kernel
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81015425) c1960tll c1960tlr (by decide +kernel) c1960tll_closed c1960tlr_closed
theorem c1960trl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960trl.values = true := by
  decide +kernel
theorem c1960trr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960trr.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3368328133726) c1960trl c1960trr (by decide +kernel) c1960trl_closed c1960trr_closed
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770089998) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 1036709477
noncomputable def c1961tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x780f9ae82dd403e6ba257500f9ae8bdd403e6ba005500f9ae80000000060000030e9180000003e5e5352500f9ae8
noncomputable def c1961tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56a47cd6ea40001d23281000a7cd6ea6f755639ae8d49558e6ba0b755639ae895d558e6ba00000003281
noncomputable def c1961tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22907427560) c1961tlll c1961tllr
noncomputable def c1961tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd4af1cd6ea55a94735ba9016f1cd6ea6f7b9f35ba9d4ae7cd6ea4b7b9f35ba995ee7cd6ea4002c735ba9
noncomputable def c1961tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001439fa9000038200019ab0e08055000038295ef1cd6ea6f7bc735ba900007cd58f55a90000382
noncomputable def c1961tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789140691881) c1961tlrl c1961tlrr
noncomputable def c1961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24594570153) c1961tll c1961tlr
noncomputable def c1961trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56a403e55595a91f358b2bab47cd6518aad66ac91e92b4000247aead000091e03f400024780555587d26
noncomputable def c1961trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x95ef58e555b52bd6395562def58e555af7b80f9556d4ae03e5558b7b80f955695ee03e555805bd639556
noncomputable def c1961trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24562865494) c1961trll c1961trlr
noncomputable def c1961trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdd59ac7598b7566b1d6695d59ac759af750007d66d494001f598b750007d6695d4001f5980078007d66
noncomputable def c1961trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbab59ac732caad66b1ccb92b59ac732eead0007ccb000a001f2acaad0007ccb92b4001f32c0fd0007ccb
noncomputable def c1961trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89683075) c1961trrl c1961trrr
noncomputable def c1961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263057597782) c1961trl c1961trr
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722375950) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x563901f27cd7358e6ac61d3561c0038000), (unpackWindows 18 3 5 0xfd5d5a92b4556af7bcaf72defa95c05bab52001f7baa57516ead49402a80028000), c1961t⟩
theorem c1961tlll_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tlll.values = true := by
  decide +kernel
theorem c1961tllr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tllr.values = true := by
  decide +kernel
theorem c1961tll_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22907427560) c1961tlll c1961tllr (by decide +kernel) c1961tlll_closed c1961tllr_closed
theorem c1961tlrl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tlrl.values = true := by
  decide +kernel
theorem c1961tlrr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tlrr.values = true := by
  decide +kernel
theorem c1961tlr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789140691881) c1961tlrl c1961tlrr (by decide +kernel) c1961tlrl_closed c1961tlrr_closed
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24594570153) c1961tll c1961tlr (by decide +kernel) c1961tll_closed c1961tlr_closed
theorem c1961trll_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trll.values = true := by
  decide +kernel
theorem c1961trlr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trlr.values = true := by
  decide +kernel
theorem c1961trl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24562865494) c1961trll c1961trlr (by decide +kernel) c1961trll_closed c1961trlr_closed
theorem c1961trrl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trrl.values = true := by
  decide +kernel
theorem c1961trrr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trrr.values = true := by
  decide +kernel
theorem c1961trr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89683075) c1961trrl c1961trrr (by decide +kernel) c1961trrl_closed c1961trrr_closed
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263057597782) c1961trl c1961trr (by decide +kernel) c1961trl_closed c1961trr_closed
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722375950) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 1036717477
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c803f103f3700320ffc003fc000c00cf00cfc000f1
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fcc0f33303cc30f333c3830cec3fc8c00e0c0383cce
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 1036733477
noncomputable def c1963tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc33f3cfc0ff0ff000c03f0cfc3ff0
noncomputable def c1963tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd3fc7ff10ff43f1fff00f1c3c73f1
noncomputable def c1963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1963tll c1963tlr
noncomputable def c1963trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ce303bc0e033800efff4032c0cb00e
noncomputable def c1963trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333ccfcef3383cecf3bfce
noncomputable def c1963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1963trl c1963trr
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1963t⟩
theorem c1963tll_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tll.values = true := by
  decide +kernel
theorem c1963tlr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tlr.values = true := by
  decide +kernel
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1963tll c1963tlr (by decide +kernel) c1963tll_closed c1963tlr_closed
theorem c1963trl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963trl.values = true := by
  decide +kernel
theorem c1963trr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963trr.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1963trl c1963trr (by decide +kernel) c1963trl_closed c1963trr_closed
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 1036789477
noncomputable def c1964tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x748ca040029f35ba9bdd403e6ba000780f9ae80000000ca0650500f9ae82dd403e6ba000000f97940000000060000034e9180015403e6ba217500f9ae8
noncomputable def c1964tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x66ad382000a0001438055000038256a40000e09fa9000038285ee7cd6ea6f7b9f35ba9016e7cd6ea650b9f35ba92dee7cd6ea40001f356bd
noncomputable def c1964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3652902411177) c1964tll c1964tlr
noncomputable def c1964trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb7b80f955685ee03e555b52800f9556016e03e555a50b80f95562ab59ab647805555a7d2682b4000247aead000091e03f400024795a91f35836
noncomputable def c1964trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ead0007ccb03f4001f32c0028007cab2ab4001f32e0ad0007ccbbdd4001f5980078007d669414001f598b750007d6685d4001f59800055a7483
noncomputable def c1964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262968206678) c1964trl c1964trr
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726570254) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3e4f9ae6ad69d3569c0038000), (unpackWindows 19 3 5 0x7eaead415a2ab57bde17b96f7942e02dd5a96a50001f7baa17516ea941402a80028000), c1964t⟩
theorem c1964tll_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tll.values = true := by
  decide +kernel
theorem c1964tlr_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tlr.values = true := by
  decide +kernel
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3652902411177) c1964tll c1964tlr (by decide +kernel) c1964tll_closed c1964tlr_closed
theorem c1964trl_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964trl.values = true := by
  decide +kernel
theorem c1964trr_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964trr.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262968206678) c1964trl c1964trr (by decide +kernel) c1964trl_closed c1964trr_closed
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726570254) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 1036797477
noncomputable def c1965tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000d48ca0617500f9ae8bdd403e6ba000780f9ae8015403e6ba350500f9ae80000000060000055a9180000003e5e50b7500f9ae8
noncomputable def c1965tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1fa90000382000a00014380001f356bd01540000e095a900003822dee7cd6ea617b9f35ba956a07cd6ea405b9f35ba9d42e7cd6ea6f7b9f35ba9
noncomputable def c1965tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703814569) c1965tll c1965tlr
noncomputable def c1965trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x217b80f9556bdee03e555805b80f9556d42e03e5558b7b80f955601559ab7498aad1f3583682b4000247aead000091e03f400024795a800f9556
noncomputable def c1965trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3f4001f32caad0007ccb82b4001f32eead0007ccb001e001f59800066ad4832dd4001f59a1750007d66bdd4001f5980028007cab
noncomputable def c1965tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3643474476390) c1965trl c1965trr
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 760911118) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7c9f35cd5b56a40038000), (unpackWindows 18 3 5 0xfd5d5a82b4556af7bc2f72defa85c05bab50001f7baa17516ead41402a80028000), c1965t⟩
theorem c1965tll_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tll.values = true := by
  decide +kernel
theorem c1965tlr_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tlr.values = true := by
  decide +kernel
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703814569) c1965tll c1965tlr (by decide +kernel) c1965tll_closed c1965tlr_closed
theorem c1965trl_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965trl.values = true := by
  decide +kernel
theorem c1965trr_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965trr.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3643474476390) c1965trl c1965trr (by decide +kernel) c1965trl_closed c1965trr_closed
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 760911118) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 2316645497
noncomputable def c1966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73fc3ff3ffc03f30fc00c3030c0f03fc
noncomputable def c1966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3303cccff038c33f3c70323038cf3
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1966t⟩
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tl.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tr.values = true := by
  decide +kernel
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 8716645497
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0e33cc0f100c033c0ff3032
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 11276645497
noncomputable def c1968tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1ba8ca040029eb19a144d003d636273400f58d80000000ca0668b00f58b8015003d636000000f5694000000006000001f751802a2c03d62e0b3400f58d8
noncomputable def c1968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x540000382b39c0000e08b341eb19d944d07ac67667341eb19d944e67ac66867399eb19a12a267ac66866899eb19a12ce67ac66840541eb19d9
noncomputable def c1968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24057158049) c1968tll c1968tlr
noncomputable def c1968trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x113980f54469ce603d5118a8980f54469a2603d5118b3980f54469a2c0001c7800000f8536000a00010380029f7540e459c0001c7805980f5446
noncomputable def c1968trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x268b0007abb001a001f15c00000fbaab459c001eaeca8b0007abb0014001f788a8b000776e44d0001ed5a7340007b56015003eed580028007aa3
noncomputable def c1968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769872919382) c1968trl c1968trr
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1195879957378) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xfb3eea03d40038000), (unpackWindows 15 3 5 0x13458a8b4e7344e659ce689951301668b3a73422682cd002a00028000), c1968t⟩
theorem c1968tll_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tll.values = true := by
  decide +kernel
theorem c1968tlr_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tlr.values = true := by
  decide +kernel
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24057158049) c1968tll c1968tlr (by decide +kernel) c1968tll_closed c1968tlr_closed
theorem c1968trl_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968trl.values = true := by
  decide +kernel
theorem c1968trr_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968trr.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769872919382) c1968trl c1968trr (by decide +kernel) c1968trl_closed c1968trr_closed
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1195879957378) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 17676645497
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff038cf3f3cc0f1c0c8ffc00c03fcfff0c0e
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 18956645497
noncomputable def c1970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff33ccc0ef0cfcf303c4ffcfff3cfc00c0cfc0ff3032
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1970t⟩
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  decide +kernel
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 21516645497
noncomputable def c1971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff3038cf303c40300ff3032
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1971t⟩
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  decide +kernel
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 24076645497
noncomputable def c1972tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c703fc30ff3c3fc30fc3c3f0000c003f0c0fc003fc
noncomputable def c1972tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8fff1fffc40032f3fc43ff103fc70ff133fc73ff1
noncomputable def c1972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1972tll c1972tlr
noncomputable def c1972trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3803cec0f38c3cec0338c0cec0038300e0033bc0ce
noncomputable def c1972trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ff0c3cf30f30c3fc00f3ccf38f3cefcf3b00f3
noncomputable def c1972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1972trl c1972trr
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1972t⟩
theorem c1972tll_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tll.values = true := by
  decide +kernel
theorem c1972tlr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tlr.values = true := by
  decide +kernel
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1972tll c1972tlr (by decide +kernel) c1972tll_closed c1972tlr_closed
theorem c1972trl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972trl.values = true := by
  decide +kernel
theorem c1972trr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972trr.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1972trl c1972trr (by decide +kernel) c1972trl_closed c1972trr_closed
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 25356645497
noncomputable def c1973tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd48ca0715500f79e0563803de7c00000003281015403de780b5500f79e0000000006000006da9180000003dde52b5500f79e0
noncomputable def c1973tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe7200000e0aaac1ef3af101540000e095880000382c56a7bceaa558a9ef3aa9016a7bceaa4b5a9ef3aa9ad6a7bceaa4aac1ef3af1
noncomputable def c1973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703543977) c1973tll c1973tlr
noncomputable def c1973trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x562a03dd538b5a80f754ead6a03dd53b15a80f754e01547db7098aac00fbe36000bb6a543aaac000081ec738000207805a80f754e
noncomputable def c1973trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e001f77caac0007bc3aab0001ef0f1ce0007bc300007db520c0028007babad54001f17b1550007c5e5638001f9b800000fb6bf
noncomputable def c1973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778731289694) c1973trl c1973trr
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7d80f73edbb6a40038000), (unpackWindows 15 3 5 0x18e7158e55582ab0ac5715ad6b52d6a02d715556aa2d5402a80028000), c1973t⟩
theorem c1973tll_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tll.values = true := by
  decide +kernel
theorem c1973tlr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tlr.values = true := by
  decide +kernel
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703543977) c1973tll c1973tlr (by decide +kernel) c1973tll_closed c1973tlr_closed
theorem c1973trl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973trl.values = true := by
  decide +kernel
theorem c1973trr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973trr.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778731289694) c1973trl c1973trr (by decide +kernel) c1973trl_closed c1973trr_closed
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 1036645537
noncomputable def c1974tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1500000e0916700003829ce67ac6684a899eb19a144e67ac66840541eb19a90000000ca0673400f58d82a1403d636000000f5694000000006000001ead18044d003d636000055a3281
noncomputable def c1974tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9a2c001eaed0ab0007abb2a14001ed591340007b569cd0001ed580028007aa344e603d511805400f55362a2603d511a68b000071e000a00010380029ead40e42ac0001c7a73980f5446
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470757864322) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7ab40038000), (unpackWindows 11 3 5 0x855a68b4e7344e6544ca854e6844d002a00028000), c1974t⟩
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tl.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tr.values = true := by
  decide +kernel
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470757864322) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 1036645557
noncomputable def c1975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc4cff1f3fc40ff1003c700f1c3fc4c3fc00ff303fc30fc0003000fc303f0f0fc3c3fc
noncomputable def c1975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3cf00f30c3cff3ceccf38f3ce003cfc0ce0c038c0ce300c8fff1fffc40032c003833ce
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1975t⟩
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tl.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tr.values = true := by
  decide +kernel
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
