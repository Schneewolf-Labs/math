import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c1947M : Machine 4 := unpackMachine4 20515439477
noncomputable def c1947tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1a04db5450b9580000090c0001800035450654b000003000000000000c018246000003006092c00000c01154b00000300
noncomputable def c1947tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6092c35e09531824b0038254c1952c00e0953183678136d7380000178136c60b9586ce8cd2418d9e04db5ce0b9580e04df44
noncomputable def c1947tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 235199256) c1947tlll c1947tllr
noncomputable def c1947tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x654000380b656090000dd1995824000380b400000000c50195844000355d187e70000d7800000204db140492e55e04db6024b9438136d8152e50e04db602e56000032571824b6d78254c1952db5e0953000066ce8cd542e56204db257152e55e04db60
noncomputable def c1947tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 111373022930252) c1947tll c1947tlr
noncomputable def c1947trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x9582578132dba56090e04cb6e0065438132db8b958003751260065400002c39845500000b0e9587c00e09d3800004db1460295824000018080000003146020063536d78275824b8136ce951952e04db3a56561f0035e09d9583536d78276560900000b0e
noncomputable def c1947trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x2e56035e04dfc0006003813579584400e04d5c00066d7813379582536ce8cbc01954db3a32f2e561b5e04cde560d4db3a78e54b9536d76208018d4db3a78e54b9400d7620892e50000d88254b940003620892e50035d88224b9536d76208b95800381327
noncomputable def c1947tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1741039127406) c1947trl c1947trr
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 426975583854637) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x1b5e00d78000e08136d36d70035d78130e04d36ce0000c0000), (unpackWindows 14 3 6 0x54b9492e59587cb95861154019595846560d00634654b6092e5609000180000), c1947t⟩
theorem c1947tlll_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tlll.values = true := by
  decide +kernel
theorem c1947tllr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tllr.values = true := by
  decide +kernel
theorem c1947tll_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 235199256) c1947tlll c1947tllr (by decide +kernel) c1947tlll_closed c1947tllr_closed
theorem c1947tlr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tlr.values = true := by
  decide +kernel
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 111373022930252) c1947tll c1947tlr (by decide +kernel) c1947tll_closed c1947tlr_closed
theorem c1947trl_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947trl.values = true := by
  decide +kernel
theorem c1947trr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947trr.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1741039127406) c1947trl c1947trr (by decide +kernel) c1947trl_closed c1947trr_closed
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 426975583854637) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 21795439477
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13ffc000fc033f0fcf0000c0f0303c3c0f3f0
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0ccf83f3e00cfc03c20c33433cd0ff34303e
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 23075439477
noncomputable def c1949tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333cf0f033cc0f3ff000f0c3cf3c3f30c3c3c3000c3030ccc33f0
noncomputable def c1949tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1f3c4ff1c3c7ffc03c4cf1cff3cfc0ff30fcfcf00fc33f0ffc
noncomputable def c1949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1949tll c1949tlr
noncomputable def c1949trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc2cf08fc2f30b0c233083c2fc0bc023c0bfcdf334fcd30080c2
noncomputable def c1949trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ffffb3fe3ff833ff3fb0fe33fbf3ef0f8f3e03f83fe
noncomputable def c1949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1949trl c1949trr
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1949t⟩
theorem c1949tll_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tll.values = true := by
  decide +kernel
theorem c1949tlr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tlr.values = true := by
  decide +kernel
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1949tll c1949tlr (by decide +kernel) c1949tll_closed c1949tlr_closed
theorem c1949trl_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949trl.values = true := by
  decide +kernel
theorem c1949trr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949trr.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1949trl c1949trr (by decide +kernel) c1949trl_closed c1949trr_closed
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 2595479477
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c4cfdc3c703103c4cf133f00fcc3f3c3000c3030c0f3cfc
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc0fcffbc3e0ff8ffeff0b3c23f0bcc23008cc20f08c3e
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 15395479477
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7cfcf0c40f1f0f00fc00c3030f0c0cfc
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0ffcfe0ff8ffe30fbc3ef3f7c020f08cfe
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 1315519477
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c230f80f100c3c3003f0cfd
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 3875519477
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0233f7cfd33c40f1c3c7cf133f00fcc3f3c3000c303030f3cfc
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcffffb3fe3ff83cfc3fbc3e03fbfc2cf08fc230f83fe
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 7715519477
noncomputable def c1954t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c3f3e00f3c03c20c3f43ffd0c0f800f1003f00cfc3cfc000303c0c00f303ffc00cf1
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1954t⟩
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954t.values = true := by
  decide +kernel
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 8995519477
noncomputable def c1955tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0ff3cffcf03f3c000c0f03003cf33f3c
noncomputable def c1955tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f7ff31003c73f31f03f00f310fcc4ff31
noncomputable def c1955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c1955tll c1955tlr
noncomputable def c1955trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f8303ecc0f8f3c20330803c20cf0bf3c2
noncomputable def c1955trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3c03cf30f3cfcfef33f83cfecf3fbfcfe
noncomputable def c1955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c1955trl c1955trr
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c1955t⟩
theorem c1955tll_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955tll.values = true := by
  decide +kernel
theorem c1955tlr_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955tlr.values = true := by
  decide +kernel
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c1955tll c1955tlr (by decide +kernel) c1955tll_closed c1955tlr_closed
theorem c1955trl_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955trl.values = true := by
  decide +kernel
theorem c1955trr_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955trr.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c1955trl c1955trr (by decide +kernel) c1955trl_closed c1955trr_closed
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 10275519477
noncomputable def c1956tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x366b96c43352000df512fbd735ca800255cd72a0cdbd735ca8000c3ae5b100090075ca8336e01d72a12f4800018000000000600cd48000180000c000da512fb8075ca8
noncomputable def c1956tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1a978eb9add7a5e3ae6b7400066b98c97a5e000ea940000eb98c9019a3ae6b740000003281019a000ea94cd4e6b97d433523ae5f512f48eb97d44bd39ae5f51a978003aa5
noncomputable def c1956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302583064532) c1956tll c1956tlr
noncomputable def c1956trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1e978eaaba6019b9aaae980668eaaba600003aaa46800066aa91a6a5e3aaae98066800048e6a5e000123800000653026a5f9ae6b75e97e6b9add00015cc4c09e97800048e
noncomputable def c1956trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcd4d73553f4bd35cd54fccd4807553f000c01d54dc00357355374bd201d54fc066d7354e66a5f5cd5399a9780754e67a5f9aaae9806680754e67a5e01d5399e97d7354e6
noncomputable def c1956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1827482020774) c1956trl c1956trr
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27622349533) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x335c8eb9ae6a01d40018000), (unpackWindows 7 3 5 0xf4bda9780cd4bd266a40030000), c1956t⟩
theorem c1956tll_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tll.values = true := by
  decide +kernel
theorem c1956tlr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tlr.values = true := by
  decide +kernel
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302583064532) c1956tll c1956tlr (by decide +kernel) c1956tll_closed c1956tlr_closed
theorem c1956trl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956trl.values = true := by
  decide +kernel
theorem c1956trr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956trr.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1827482020774) c1956trl c1956trr (by decide +kernel) c1956trl_closed c1956trr_closed
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27622349533) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 14115519477
noncomputable def c1957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0f83c230f83ff33f7cfc03c40fc00c3c3033f3cfd
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1957t⟩
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  decide +kernel
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 15395519477
noncomputable def c1958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c230f80f100c3c3003f0cfd
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1958t⟩
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  decide +kernel
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 16675519477
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd03c4cf1f3c40fc33f3c3000c3030f0f3cfc
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfe0f08c3ef0f83fe
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 20515519477
noncomputable def c1960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf1fff03fc3ff00f133f3c3c03f3c3000c30300fc3cfc
noncomputable def c1960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffffff83fe3ff83ff33f8c3ef0fbc0233f7cfd0f0bcfe
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1960t⟩
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tl.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tr.values = true := by
  decide +kernel
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 21795519477
noncomputable def c1961tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xabea39adf30cda80037ccabea000df30cda8e6b7cc000c000da500030e6b6c400000000600cd48000180abd200006000032e6b6c4
noncomputable def c1961tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b578e6b9d56d5e000e695f5780039a5019a39ae7540002e6b899abeab9adf300000003281000039ae26406680039a5
noncomputable def c1961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 883335542732) c1961tll c1961tlr
noncomputable def c1961trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6d5e01ceab9b57800048e7d5e00012380668073aae00000194c080004d71302019ab9ae755b57ae6b9d57d5eb9ae754066800048e
noncomputable def c1961trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2afacd735bf336a01cd6feafa80735bf336b35cd6fc00300735b7019b35ceab9b57cd73aae7d5f35ceab80034d735b7
noncomputable def c1961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153792354990) c1961trl c1961trr
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153807002069) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26b980735cd639ac0018000), (unpackWindows 7 3 5 0x157d4cdabeaf6d5e03340030000), c1961t⟩
theorem c1961tll_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tll.values = true := by
  decide +kernel
theorem c1961tlr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tlr.values = true := by
  decide +kernel
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 883335542732) c1961tll c1961tlr (by decide +kernel) c1961tll_closed c1961tlr_closed
theorem c1961trl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trl.values = true := by
  decide +kernel
theorem c1961trr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trr.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153792354990) c1961trl c1961trr (by decide +kernel) c1961trl_closed c1961trr_closed
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153807002069) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 23075519477
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c7ffc0ff0ffc03c40fc33f3c3000c3030f0f3cfc
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffffe0ff8ffe0fffc3e33f83c2f3f7c0230fbcfe
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 102599477
noncomputable def c1963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300333fbcfeff0b3c23f08c3ef0340f1c3c70fc00c00fcf0c43c2
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1963t⟩
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  decide +kernel
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 230599477
noncomputable def c1964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00ccfef3fbfc2cf08fc230f8002c3c7c0df0c403003f30fc03c43c2
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1964t⟩
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  decide +kernel
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 294599477
noncomputable def c1965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fcfe000cc3e3f0bfc233f83c2c3c7c0df0c403003f30fc03c73c2
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1965t⟩
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  decide +kernel
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 486599477
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec00c0fe0f08c3e33f80f13034c3100c00fcf0c7c0d
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 806599477
noncomputable def c1967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c70f13034c3100c00fcc3f3c31
noncomputable def c1967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c3f8cfef3f8c3ecf08fc2ff080fe
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1967t⟩
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tl.values = true := by
  decide +kernel
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tr.values = true := by
  decide +kernel
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 934599477
noncomputable def c1968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0b0f1f037c3100c00fcc3f00f1
noncomputable def c1968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cccfe3f0bfc230fbcfe
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1968t⟩
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tl.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tr.values = true := by
  decide +kernel
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 7718639477
noncomputable def c1969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf034ff1ffc4cf1fcc40f1f3c43fc00f00fcc3c0030c0c3330cfc3c31
noncomputable def c1969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f303c30f0ff8f3e33f8ffe0f08c023c08fcd3337ccdff34c3e
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1969t⟩
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tl.values = true := by
  decide +kernel
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tr.values = true := by
  decide +kernel
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 20518639477
noncomputable def c1970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f08c3e33f80f100c00fcf0c7c0d
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1970t⟩
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  decide +kernel
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 230679477
noncomputable def c1971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ccfef3fbfc2cf08fc230fb002c3c7c3df0c403003f30fc03c43c2
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1971t⟩
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  decide +kernel
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 294679477
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0b0f1f0f7c3100c00fcc3f00f1
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00ccfe3f0bfc230fbcfe
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 486679477
noncomputable def c1973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef00c3c230f8cfe03c4c3d00c00fcf0c7c3d
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1973t⟩
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  decide +kernel
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 550679477
noncomputable def c1974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef00cc3ef0f8cfe03c7c3d00c00fcf0c43c2
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1974t⟩
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  decide +kernel
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 806679477
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3e33fbcfe03c7c3d00c00fcf0c43c2
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 934679477
noncomputable def c1976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3e33fbcfe03c7c3d00c00fcf0c43c2
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1976t⟩
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  decide +kernel
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 1062679477
noncomputable def c1977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cfc3e0f08c3e33fbc3103c4cfc00c00fcf3f3c3d
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1977t⟩
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  decide +kernel
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 1190679477
noncomputable def c1978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3e33fbcfe03c7c3d00c00fcf0c43c2
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1978t⟩
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  decide +kernel
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 20518719477
noncomputable def c1979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3c230f8cfef0c40f100c00fc0ff3c3d
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1979t⟩
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  decide +kernel
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 14188967477
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc0333fcffe30f83fefffbc0233c7cf103f0030c0c3c3c03c43c2
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 1452967477
noncomputable def c1981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3008cc2c3c4cf1f3c70fcc0c703c00c303003f00f1
noncomputable def c1981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3ffbffef00cc3e0ff8fc20f0b3c2ff0b3fe
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1981t⟩
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tl.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tr.values = true := by
  decide +kernel
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 4012967477
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30bcf1c3c4cf1300b0fcc0c703c00c303003f00f1
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc033ffbffef00cc3e0ffbfc2cf08fc2c0fb3fe
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 5292967477
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c230080c233c40f1c3c7cf100c40fcc3f003c00c3030c0f3031
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf000cffefffbc030ffbfc230fb3c2f3083c23f0b3fe
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 7852967477
noncomputable def c1984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf103c70fcc0c70f1fcf333c3cf303c00c30300cf00fc
noncomputable def c1984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffffb3fe3ffbc0330f8fc2ff083c2330bcc2cf083fe
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1984t⟩
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tl.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tr.values = true := by
  decide +kernel
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 11692967477
noncomputable def c1985tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03130cf3c33c003f3c03c000c0c030300f0033c
noncomputable def c1985tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c2cc00830c2cc30830f130cc7c331003c730f1
noncomputable def c1985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1985tll c1985tlr
noncomputable def c1985trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00300ff8c3fef0ff803c20f30b3cc23f308303e
noncomputable def c1985trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33fc30f0c33c030f0f00f3c033f00cc30f
noncomputable def c1985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3075) c1985trl c1985trr
noncomputable def c1985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c1985tl c1985tr
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1985t⟩
theorem c1985tll_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tll.values = true := by
  decide +kernel
theorem c1985tlr_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tlr.values = true := by
  decide +kernel
theorem c1985tl_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1985tll c1985tlr (by decide +kernel) c1985tll_closed c1985tlr_closed
theorem c1985trl_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985trl.values = true := by
  decide +kernel
theorem c1985trr_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985trr.values = true := by
  decide +kernel
theorem c1985tr_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3075) c1985trl c1985trr (by decide +kernel) c1985trl_closed c1985trr_closed
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c1985tl c1985tr (by decide +kernel) c1985tl_closed c1985tr_closed
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 14252967477
noncomputable def c1986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f008cf103c70f1f3c40fcc3f303c00c3030f0f3031
noncomputable def c1986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffecff8ffef00ffc230fb3c2f3083c23f083fe
noncomputable def c1986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1986tl c1986tr
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1986t⟩
theorem c1986tl_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tl.values = true := by
  decide +kernel
theorem c1986tr_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tr.values = true := by
  decide +kernel
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1986tl c1986tr (by decide +kernel) c1986tl_closed c1986tr_closed
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 16812967477
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30bcf1c3c4cf1300b0fcc0c703c00c303003f00f1
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffef00fc3e0ffbfc2cf08fc230fb3fe
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 18092967477
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30bcf1c3c4cf1300b0fcc0c703c00c303003f00f1
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffffbc03f0fc3fecffbfc2cf08fc230f8ffe
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 20652967477
noncomputable def c1989tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f00fc00c3030c0f30fc
noncomputable def c1989tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008cf1f3c40f13ff3ffcc0c70f1
noncomputable def c1989tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1989tll c1989tlr
noncomputable def c1989trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3ef0f8fc2f3083c2cf0bfc2
noncomputable def c1989trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffe0ffb3fe3ffbc03
noncomputable def c1989tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1989trl c1989trr
noncomputable def c1989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1989tl c1989tr
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1989t⟩
theorem c1989tll_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tll.values = true := by
  decide +kernel
theorem c1989tlr_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tlr.values = true := by
  decide +kernel
theorem c1989tl_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1989tll c1989tlr (by decide +kernel) c1989tll_closed c1989tlr_closed
theorem c1989trl_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989trl.values = true := by
  decide +kernel
theorem c1989trr_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989trr.values = true := by
  decide +kernel
theorem c1989tr_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1989trl c1989trr (by decide +kernel) c1989trl_closed c1989trr_closed
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1989tl c1989tr (by decide +kernel) c1989tl_closed c1989tr_closed
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 23212967477
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3008cc2c3c4cf1f3c70fcc0c703c00c303003f00f1
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffef00cc3e0ff8fc20f0b3c2ff0b3fe
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 236967477
noncomputable def c1991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc03cf08fc2ff0b0f1c00b0fc00c00fc03c43c2
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1991t⟩
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  decide +kernel
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 300967477
noncomputable def c1992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f00cc3e3f0bfc2000f0f10f0b0fc00c00fc03c73c2
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1992t⟩
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  decide +kernel
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 5548967477
noncomputable def c1993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0083c2c3c4cf1f3c40fcc3f0c3c00c3030f0f00f1
noncomputable def c1993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000fc03c03f3fe3ff8c3e3f0bfc20ffbffe
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1993t⟩
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tl.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tr.values = true := by
  decide +kernel
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 11948967477
noncomputable def c1994tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf3030cc3c33033cc0cc30000c0c030f00c3cc30
noncomputable def c1994tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cff0f3fc0c3f0f03c0ccf0f33c3c3f0
noncomputable def c1994tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49392) c1994tllll c1994tlllr
noncomputable def c1994tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf03c3ccf0f0cc3cf00f0303ccc0f3cc3c
noncomputable def c1994tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f33f3c003f3cf3c0ccf3333c33cf03f3c
noncomputable def c1994tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c1994tllrl c1994tllrr
noncomputable def c1994tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49212) c1994tlll c1994tllr
noncomputable def c1994tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f133ff3cffc003c4c3fc033f0ccfcf33f3c3fc
noncomputable def c1994tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc733f13cfc4fcf13c3c43cf1cf3c433f1
noncomputable def c1994tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1994tlrll c1994tlrlr
noncomputable def c1994tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0b3c023f008f0023ffc43002cc0083c02
noncomputable def c1994tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf08fcc200f08f0c2cfc08ff02cc30b3cc2
noncomputable def c1994tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c1994tlrrl c1994tlrrr
noncomputable def c1994tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1994tlrl c1994tlrr
noncomputable def c1994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c1994tll c1994tlr
noncomputable def c1994trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ecf0f8333ecccfb303ecff08ffc20c0f83c3e
noncomputable def c1994trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff833feccff8c3fecc3fb3cfe00ffbc3fe
noncomputable def c1994trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212798) c1994trlll c1994trllr
noncomputable def c1994trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f30033c00c0003f3ff83ffecfff83003
noncomputable def c1994trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff0cfcc33cf0cff03cf00cfc033cc0cf0c3
noncomputable def c1994trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c1994trlrl c1994trlrr
noncomputable def c1994trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c1994trll c1994trlr
noncomputable def c1994trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf303c0c0f3303f300f3003fc00f0c03cf00f
noncomputable def c1994trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc3c330fccc3cc30fcf03cfc0f00c3fc30f
noncomputable def c1994trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15375) c1994trrll c1994trrlr
noncomputable def c1994trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c30cfcc33f3f0f33c3fcf0f0fc3cff0f
noncomputable def c1994trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3c3fcfcff3f33cfcf33cfccf0cf3cf3cf
noncomputable def c1994trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15567) c1994trrrl c1994trrrr
noncomputable def c1994trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3855) c1994trrl c1994trrr
noncomputable def c1994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c1994trl c1994trr
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0x3f30fc300), c1994t⟩
theorem c1994tllll_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tllll.values = true := by
  decide +kernel
theorem c1994tlllr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tlllr.values = true := by
  decide +kernel
theorem c1994tlll_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49392) c1994tllll c1994tlllr (by decide +kernel) c1994tllll_closed c1994tlllr_closed
theorem c1994tllrl_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tllrl.values = true := by
  decide +kernel
theorem c1994tllrr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tllrr.values = true := by
  decide +kernel
theorem c1994tllr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c1994tllrl c1994tllrr (by decide +kernel) c1994tllrl_closed c1994tllrr_closed
theorem c1994tll_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49212) c1994tlll c1994tllr (by decide +kernel) c1994tlll_closed c1994tllr_closed
theorem c1994tlrll_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tlrll.values = true := by
  decide +kernel
theorem c1994tlrlr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tlrlr.values = true := by
  decide +kernel
theorem c1994tlrl_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1994tlrll c1994tlrlr (by decide +kernel) c1994tlrll_closed c1994tlrlr_closed
theorem c1994tlrrl_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tlrrl.values = true := by
  decide +kernel
theorem c1994tlrrr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tlrrr.values = true := by
  decide +kernel
theorem c1994tlrr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c1994tlrrl c1994tlrrr (by decide +kernel) c1994tlrrl_closed c1994tlrrr_closed
theorem c1994tlr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1994tlrl c1994tlrr (by decide +kernel) c1994tlrl_closed c1994tlrr_closed
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c1994tll c1994tlr (by decide +kernel) c1994tll_closed c1994tlr_closed
theorem c1994trlll_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trlll.values = true := by
  decide +kernel
theorem c1994trllr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trllr.values = true := by
  decide +kernel
theorem c1994trll_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212798) c1994trlll c1994trllr (by decide +kernel) c1994trlll_closed c1994trllr_closed
theorem c1994trlrl_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trlrl.values = true := by
  decide +kernel
theorem c1994trlrr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trlrr.values = true := by
  decide +kernel
theorem c1994trlr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c1994trlrl c1994trlrr (by decide +kernel) c1994trlrl_closed c1994trlrr_closed
theorem c1994trl_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c1994trll c1994trlr (by decide +kernel) c1994trll_closed c1994trlr_closed
theorem c1994trrll_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trrll.values = true := by
  decide +kernel
theorem c1994trrlr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trrlr.values = true := by
  decide +kernel
theorem c1994trrl_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15375) c1994trrll c1994trrlr (by decide +kernel) c1994trrll_closed c1994trrlr_closed
theorem c1994trrrl_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trrrl.values = true := by
  decide +kernel
theorem c1994trrrr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trrrr.values = true := by
  decide +kernel
theorem c1994trrr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15567) c1994trrrl c1994trrrr (by decide +kernel) c1994trrrl_closed c1994trrrr_closed
theorem c1994trr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3855) c1994trrl c1994trrr (by decide +kernel) c1994trrl_closed c1994trrr_closed
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c1994trl c1994trr (by decide +kernel) c1994trl_closed c1994trr_closed
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 14508967477
noncomputable def c1995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7c3c00c303030f00fc
noncomputable def c1995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fcffe0f08c3e0ffbffe
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1995t⟩
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tl.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tr.values = true := by
  decide +kernel
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 24748967477
noncomputable def c1996tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33f3c3fc003f3c0fc033f3303c0fcf00f30000c3c0300c0f33f3c
noncomputable def c1996tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcfb30fe0c0fb303e0fcf803c23cf080cf1003c4f0f13c008ffc2
noncomputable def c1996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249852) c1996tll c1996tlr
noncomputable def c1996trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3fcf0ff3c0fcff3f0c3fcf3c303f0f3ffe0cffb33fe3c00cffc3
noncomputable def c1996trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfffcffff03fffcfff0fffc33ffccffc03ffcf3fcfcfff0ffcf3ff
noncomputable def c1996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15615) c1996trl c1996trr
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212222) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c1996t⟩
theorem c1996tll_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tll.values = true := by
  decide +kernel
theorem c1996tlr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tlr.values = true := by
  decide +kernel
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249852) c1996tll c1996tlr (by decide +kernel) c1996tll_closed c1996tlr_closed
theorem c1996trl_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996trl.values = true := by
  decide +kernel
theorem c1996trr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996trr.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15615) c1996trl c1996trr (by decide +kernel) c1996trl_closed c1996trr_closed
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212222) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 492991477
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc030f0b3c23f0b0f130370fc00c00fc03c7002
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 493031477
noncomputable def c1998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00c3c200f8c3e0034c0d00c00fc03c4002
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1998t⟩
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  decide +kernel
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 493079477
noncomputable def c1999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030f08c3e03c403003f0c3d
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1999t⟩
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  decide +kernel
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 493095477
noncomputable def c2000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030f08c3e03c403003f0c3d
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2000t⟩
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  decide +kernel
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 556967477
noncomputable def c2001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30fbc0303c403003f03c2
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2001t⟩
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  decide +kernel
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 8300967477
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c40fcc3f00f1c0f033c00c303000f333c
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f3fef00cc0f3f08c3e33083c2cf083fe
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 15980967477
noncomputable def c2003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccfef3fbc0303c43c200c00fcf0c4c3e
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2003t⟩
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  decide +kernel
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 21100967477
noncomputable def c2004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0303c403003f03c2
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2004t⟩
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  decide +kernel
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 748991477
noncomputable def c2005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3e30cffc2cf08fc2c0fbccdc3c4ccdc3f0030f0c00fc03c43c2
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2005t⟩
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  decide +kernel
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 749071477
noncomputable def c2006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3c230fbc3e03c4cfd00c3c3003f3cfd
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2006t⟩
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  decide +kernel
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 2092967477
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf0bcf1c3c4cf1300b0fcf0c703c00c303003f00f1
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffffbc33f03c3fecff8cfeff08c3ef3f8ffe
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 4652967477
noncomputable def c2008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcfef0ccc3e3f0bfc233f83c2c3c7002f0c403003f30fc03c73c2
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2008t⟩
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  decide +kernel
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 5932967477
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0b0f10f0b3c230c7c3100c00fcc3f00f1
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0cfc33303ccfe30f80fec3fbcfe
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 8492967477
noncomputable def c2010tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf033cccf0c3c00c3030c0f3c3c
noncomputable def c2010tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008cf1f3c40f103f30fcf0c70f1
noncomputable def c2010tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2010tll c2010tlr
noncomputable def c2010trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbfc230fb3c2330bcc20f08fc2
noncomputable def c2010trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fffe0ffb3fe3ffbc33
noncomputable def c2010tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2010trl c2010trr
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2010t⟩
theorem c2010tll_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tll.values = true := by
  decide +kernel
theorem c2010tlr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tlr.values = true := by
  decide +kernel
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2010tll c2010tlr (by decide +kernel) c2010tll_closed c2010tlr_closed
theorem c2010trl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010trl.values = true := by
  decide +kernel
theorem c2010trr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010trr.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2010trl c2010trr (by decide +kernel) c2010trl_closed c2010trr_closed
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 11052967477
noncomputable def c2011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03fc3e33fbcfe03c43c200c00fcf0c4c3e
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2011t⟩
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  decide +kernel
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 12332967477
noncomputable def c2012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00cccfef3fbc3330f80f10f08c3100c00fcf0c40fe
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2012t⟩
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  decide +kernel
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 16172967477
noncomputable def c2013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3fbc3303c43c200c00fcf0c4c3e
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2013t⟩
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  decide +kernel
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 17452967477
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcf1f0083c2f0c40f100c303003f0cf1
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fcffe33fbcfe0ffbffe
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 18732967477
noncomputable def c2015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3fbc3303c43c200c00fcf0c4c3e
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2015t⟩
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  decide +kernel
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 21292967477
noncomputable def c2016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccfe30fbc3ef3fbc3103c4cfc00c00fcf3f03c2
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2016t⟩
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  decide +kernel
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 23852967477
noncomputable def c2017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3fbc3303c43c200c00fcf0c4c3e
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2017t⟩
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  decide +kernel
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 14956967477
noncomputable def c2018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fcffe30f83fefffbc0233c7cf103f0030c0c3c3c03c43c2
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2018t⟩
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  decide +kernel
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 940967477
noncomputable def c2019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30fbc3303c403003f03c2
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2019t⟩
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  decide +kernel
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 1068967477
noncomputable def c2020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f08c3ef0fbcfc00c00fc33f00f1
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2020t⟩
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  decide +kernel
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 1132991477
noncomputable def c2021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3e30cc03ecf08fc2c0f8ccd03370cd03c403003f30fcc3c43c2
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2021t⟩
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  decide +kernel
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 1133071477
noncomputable def c2022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f08c3ef0f8cfd00c00fc03c7cfd
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2022t⟩
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  decide +kernel
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 16556967477
noncomputable def c2023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3fbc3303c43c200c00fcf0c4c3e
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2023t⟩
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  decide +kernel
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 8940967477
noncomputable def c2024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c70fc03c70f10cf333c00c3030c0f00fc
noncomputable def c2024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ffb3fef0ccfc233083c2cf08c3e
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2024t⟩
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  decide +kernel
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 15340967477
noncomputable def c2025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fcffe30f83fefffbc0233c7cf103f0030c0c3c3c03c43c2
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2025t⟩
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  decide +kernel
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 21740967477
noncomputable def c2026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3cfc00c00fc33f03fc
noncomputable def c2026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfe30fbc3e33fbc33
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2026t⟩
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  decide +kernel
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 51367477
noncomputable def c2027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x3c230f803003f00f1
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2027t⟩
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  decide +kernel
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 2614599477
noncomputable def c2028tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd4940000a0406a0eef8dc66a83bbe37352e0000894000000006039130000180333800022500030003894
noncomputable def c2028tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1983bbefc59aa0ef9645a334000e57400300096450000000ca059c88003b999722000ee6406a0ef9645
noncomputable def c2028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 879662989953) c2028tll c2028tlr
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd51801df59c0660000d27351801df59c0660005e6ad4b801ddf1a8cd5df7a4a66a4000143f5488077cbe000d77de8c8d488077cbe01a200012399c8800030297220000c08000006530266a400178a8cce00777c6
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1763368172529) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bbc0018000), (unpackWindows 13 3 5 0x6a5c333946699aa00d466a52e459c8ea8c351803300030000), c2028t⟩
theorem c2028tll_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tll.values = true := by
  decide +kernel
theorem c2028tlr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tlr.values = true := by
  decide +kernel
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 879662989953) c2028tll c2028tlr (by decide +kernel) c2028tll_closed c2028tlr_closed
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1763368172529) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 118639477
noncomputable def c2029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff830330f83cd0f08cfe0fc43fc03c43f000c00f003f00cd
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2029t⟩
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  decide +kernel
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 182639477
noncomputable def c2030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3030f08c3e03c403003f00cd
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2030t⟩
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  decide +kernel
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 246639477
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c4cf10fc40fc00c303000f03fc
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3fe3ff8c3e30080c20f08cfe
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 438639477
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc3e3cf80cd00c00fc03c43c2
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 502639477
noncomputable def c2033tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f03fc0cf333c03f33f000f333000c3030c3c303c
noncomputable def c2033tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cdcfc4ff100370f133c4c3100c703103c43f1
noncomputable def c2033tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2033tll c2033tlr
noncomputable def c2033trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f8f3e0f0b3c23f080c2c308c020f373cd3c08cc2
noncomputable def c2033trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f003300c303cff8ffec3f8cfe0ff8003
noncomputable def c2033tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2033trl c2033trr
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2033t⟩
theorem c2033tll_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tll.values = true := by
  decide +kernel
theorem c2033tlr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tlr.values = true := by
  decide +kernel
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2033tll c2033tlr (by decide +kernel) c2033tll_closed c2033tlr_closed
theorem c2033trl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033trl.values = true := by
  decide +kernel
theorem c2033trr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033trr.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2033trl c2033trr (by decide +kernel) c2033trl_closed c2033trr_closed
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 566639477
noncomputable def c2034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3c230f8f3e03c40cd00c033003f0002
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2034t⟩
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  decide +kernel
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 630639477
noncomputable def c2035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f8f3e000c0cd00c00fc03c43c2
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2035t⟩
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  decide +kernel
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 758639477
noncomputable def c2036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0cccc3e0f343c233f83fc03c4ff000c0cf003f00cd
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2036t⟩
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  decide +kernel
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 822639477
noncomputable def c2037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330ff8ffe30f83cd0f08cfe3fc4cf10fc43fc00c00fc03c40cd
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2037t⟩
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  decide +kernel
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 1078639477
noncomputable def c2038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83333cf83c230f8cfe03340f10fc40fc00c00f00ff03cd
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2038t⟩
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  decide +kernel
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 1142639477
noncomputable def c2039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc3e3cf80cd00c00fc03c43c2
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2039t⟩
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  decide +kernel
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 1206639477
noncomputable def c2040tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c2040tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3373f13fc40cdc3c4cf10ff33fc03c43f1
noncomputable def c2040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c2040tll c2040tlr
noncomputable def c2040trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83c2cf08fc2030b0c2cf34c023c08cc2
noncomputable def c2040trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333ff8333cccc3fe03fb0fe33fb3fe
noncomputable def c2040tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2040trl c2040trr
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2040t⟩
theorem c2040tll_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tll.values = true := by
  decide +kernel
theorem c2040tlr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tlr.values = true := by
  decide +kernel
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c2040tll c2040tlr (by decide +kernel) c2040tll_closed c2040tlr_closed
theorem c2040trl_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040trl.values = true := by
  decide +kernel
theorem c2040trr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040trr.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2040trl c2040trr (by decide +kernel) c2040trl_closed c2040trr_closed
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 1270639477
noncomputable def c2041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33ff8f3e33f83330f080cd0f343fc00c00fc03c4c3e
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2041t⟩
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  decide +kernel
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 2614679477
noncomputable def c2042tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd4d40000a040033ef58dc000d5ed637353f000089400000000603d130000180337c00022500030003894
noncomputable def c2042tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd5ee5b1400300096c5000cfbe5b140003ef5b990000000ca05be88003b999fa2000ee6400057b5b99
noncomputable def c2042tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 883957957249) c2042tlll c2042tllr
noncomputable def c2042tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6fa20000c09ba98eefbf99ea63bbefe753d57b59f5d4f4fbd67d4cdd57b59f5019a3bbefe67a9d7b5ee9019b5ed7ba5ba9d7b5ee96ea6fbd7ba4cdd0eef9ddd4f43bbe774066bef5ee99ea6fbd7ba4cdd3ef59f5
noncomputable def c2042tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3658506844637) c2042tll c2042tlr
noncomputable def c2042trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd7af6ada7a98005f2a000d77dead8068800048e00000194c080005eb73020001dadcc09ba98005f2a
noncomputable def c2042trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd4f5daf6b3b53d5ebdace3375daf6b3b53d5df7ace337c01ddf1b53f00777c6337577deb38cdd5ebdace
noncomputable def c2042trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 929815222) c2042trll c2042trlr
noncomputable def c2042trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x19bdaf759c066ddf7d67019b7af759dba9f6bdd576ea77af755e7a9debdd579ea7daf755dba9ddf7d576ea601df4fe7a98077d3f9ea6000143c068debdcd601a3daf73580668005f6a019a000349e7a9ddf7d57
noncomputable def c2042tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28150037718) c2042trl c2042trr
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2742470836994) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x76bdbd7b77dc03bd7b57dea3bbc0018000), (unpackWindows 11 3 5 0x1a9f8cdf6a7a33753d4dba9cfd16fa203340030000), c2042t⟩
theorem c2042tlll_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlll.values = true := by
  decide +kernel
theorem c2042tllr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tllr.values = true := by
  decide +kernel
theorem c2042tll_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 883957957249) c2042tlll c2042tllr (by decide +kernel) c2042tlll_closed c2042tllr_closed
theorem c2042tlr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tlr.values = true := by
  decide +kernel
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3658506844637) c2042tll c2042tlr (by decide +kernel) c2042tll_closed c2042tlr_closed
theorem c2042trll_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trll.values = true := by
  decide +kernel
theorem c2042trlr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trlr.values = true := by
  decide +kernel
theorem c2042trl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 929815222) c2042trll c2042trlr (by decide +kernel) c2042trll_closed c2042trlr_closed
theorem c2042trr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042trr.values = true := by
  decide +kernel
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28150037718) c2042trl c2042trr (by decide +kernel) c2042trl_closed c2042trr_closed
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2742470836994) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 118719477
noncomputable def c2043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c30f08c3e03c403003f00fd
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2043t⟩
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  decide +kernel
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 182719477
noncomputable def c2044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c30f08c3e03c403003f00fd
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2044t⟩
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  decide +kernel
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 246719477
noncomputable def c2045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83c333f8c3e03f83fe0ff43f103f43fc00c00fc03c43c2
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2045t⟩
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  decide +kernel
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 438719477
noncomputable def c2046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0cf3e0f08c3e33f80f103f40fc00c03300ff03fd
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2046t⟩
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  decide +kernel
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 502719477
noncomputable def c2047tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f03fc0cf333c03f33f000f333000c3030c3c303c
noncomputable def c2047tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf40fdcfc4ff10cf70f133c4f310cc733103c43f1
noncomputable def c2047tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2047tll c2047tlr
noncomputable def c2047trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f8f3e0f0b3c23f080c2c308c020ff73fd3c08cc2
noncomputable def c2047trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c3cff8ffec3f8cfe0ff80c3
noncomputable def c2047tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2047trl c2047trr
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2047t⟩
theorem c2047tll_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tll.values = true := by
  decide +kernel
theorem c2047tlr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tlr.values = true := by
  decide +kernel
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2047tll c2047tlr (by decide +kernel) c2047tll_closed c2047tlr_closed
theorem c2047trl_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047trl.values = true := by
  decide +kernel
theorem c2047trr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047trr.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2047trl c2047trr (by decide +kernel) c2047trl_closed c2047trr_closed
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 566719477
noncomputable def c2048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333f8ffe0f083fd0c08c3e0fc43fc03c43f000c00f003f00fd
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2048t⟩
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  decide +kernel
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 630719477
noncomputable def c2049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c33ff8f3e33f80030f080fd0ff43fc00c00fc03c4c3e
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2049t⟩
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  decide +kernel
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 886719477
noncomputable def c2050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc3c230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2050t⟩
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  decide +kernel
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 1078719477
noncomputable def c2051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fccc3e0ff43c233f80f10fc40fc00c03f00ff00fd
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2051t⟩
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  decide +kernel
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 1142719477
noncomputable def c2052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f30f08c3e33f83f103f43fc00c00fc03c43fd
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2052t⟩
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  decide +kernel
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 1206719477
noncomputable def c2053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc3c230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2053t⟩
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  decide +kernel
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 1270719477
noncomputable def c2054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc3c230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2054t⟩
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  decide +kernel
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 1724967477
noncomputable def c2055tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x65f1cdd6eb197c557cdb0019955f2e930c6557cba465f001d6eb0000557c99801980002e900030003794000000006019730000180000cbe4de530c60000ba4
noncomputable def c2055tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x653020001c994c098cbaf9bae1332e0000c098cb8000302332e000ea658cb8003a99be18be6ef1000000032810000be4ca04ccbaf9bae1
noncomputable def c2055tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3265785772996) c2055tll c2055tlr
noncomputable def c2055trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xccb8eabc72632e3aaf1c806673755dec319cdd577b0cbd57c4eebe2ebe6e35806600755dec32e0001238067d57c4cebe2e000e35b0c600755de
noncomputable def c2055trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x197c007165f65f1cdc597c0032f8963fbe18002597ef862f8965f000dbaaf8cef866eabe33632fbaaf1c80030eabe33be183aaf8cc003000963f
noncomputable def c2055tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 879376383090) c2055trl c2055trr
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783070862) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x557c5f37cdd403aaf93dd563aac0018000), (unpackWindows 8 3 5 0x65f0c65cccbdf0cc31803300030000), c2055t⟩
theorem c2055tll_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055tll.values = true := by
  decide +kernel
theorem c2055tlr_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055tlr.values = true := by
  decide +kernel
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3265785772996) c2055tll c2055tlr (by decide +kernel) c2055tll_closed c2055tlr_closed
theorem c2055trl_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055trl.values = true := by
  decide +kernel
theorem c2055trr_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055trr.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 879376383090) c2055trl c2055trr (by decide +kernel) c2055trl_closed c2055trr_closed
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783070862) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 1788967477
noncomputable def c2056tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x34d7c7cc33f001ceeb28fc0073bac7e18000ef100660000ba4000000006019730000180000c000de530c60000ba4
noncomputable def c2056tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x332e0000c08cfc4d7cdb1a3f135f36c58cb8003999a3e935f1fb00000003281332e000e6640004d7c999
noncomputable def c2056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 891823835116) c2056tll c2056tlr
noncomputable def c2056trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19ebe6e98806600735dec31801cd77b0cb800048e00000194c080002f93302019e0001239f8b80038ce
noncomputable def c2056trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa3f001c597df86000965f33f001c597df860e6be33019e39af1c9f478e6bc72000c39af8cc003000963f
noncomputable def c2056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2149546834530) c2056trl c2056trr
noncomputable def c2056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1703894057730) c2056tl c2056tr
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4d7c00e639ac0018000), (unpackWindows 13 3 5 0x51f833f0c65cccbd1f433e8fa3c067bf0cc31803300030000), c2056t⟩
theorem c2056tll_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tll.values = true := by
  decide +kernel
theorem c2056tlr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tlr.values = true := by
  decide +kernel
theorem c2056tl_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 891823835116) c2056tll c2056tlr (by decide +kernel) c2056tll_closed c2056tlr_closed
theorem c2056trl_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056trl.values = true := by
  decide +kernel
theorem c2056trr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056trr.values = true := by
  decide +kernel
theorem c2056tr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2149546834530) c2056trl c2056trr (by decide +kernel) c2056trl_closed c2056trr_closed
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1703894057730) c2056tl c2056tr (by decide +kernel) c2056tl_closed c2056tr_closed
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 2364967477
noncomputable def c2057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10ff00f133c403c00c30300fc00fc
noncomputable def c2057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c3fe0f08c3e33f8ffe
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2057t⟩
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tl.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tr.values = true := by
  decide +kernel
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 2428967477
noncomputable def c2058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f133c40fc00c303000f03fc
noncomputable def c2058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c3fe0f08c3e33f8ffe
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2058t⟩
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tl.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tr.values = true := by
  decide +kernel
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 2620975477
noncomputable def c2059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08c3e03c403003f000d
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2059t⟩
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  decide +kernel
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 2620991477
noncomputable def c2060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c230f800d00c00fc03c4002
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2060t⟩
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  decide +kernel
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 2621015477
noncomputable def c2061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08c3e03c403003f000d
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2061t⟩
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  decide +kernel
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 2621031477
noncomputable def c2062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c230f800d00c00fc03c4002
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2062t⟩
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  decide +kernel
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
