import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def c766M : Machine 4 := unpackMachine4 21806708667
noncomputable def c766tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d0fff00031000f4303c000003000fc00033fc
noncomputable def c766tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf20fff4fffd3c0c8f3fd3c3f403fd0cff40ffd
noncomputable def c766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c766tll c766tlr
noncomputable def c766trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03f03ff83ffe3fff833fe0c3f8f0fe00ff8f3fe
noncomputable def c766trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffffcffc3fff3fffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c766trl c766trr
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c766t⟩
theorem c766tll_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tll.values = true := by
  decide +kernel
theorem c766tlr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tlr.values = true := by
  decide +kernel
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c766tll c766tlr (by decide +kernel) c766tll_closed c766tlr_closed
theorem c766trl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trl.values = true := by
  decide +kernel
theorem c766trr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trr.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c766trl c766trr (by decide +kernel) c766trl_closed c766trr_closed
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 2) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 2622708667
noncomputable def c767tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc430fc3c3f3f0fc0c0f0f03c000003000fc003f03c
noncomputable def c767tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032303f7c0fd3c0cbf03d300f7c03d3c0f400fd
noncomputable def c767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c767tll c767tlr
noncomputable def c767trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03e3cfcbf3f23c0f803f20c3c8f0f2fc3c833f2
noncomputable def c767trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cf00f3c33cf3cf3cf0cf3c3fbf0fe0c33ff0cf
noncomputable def c767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c767trl c767trr
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c767t⟩
theorem c767tll_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tll.values = true := by
  decide +kernel
theorem c767tlr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tlr.values = true := by
  decide +kernel
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c767tll c767tlr (by decide +kernel) c767tll_closed c767tlr_closed
theorem c767trl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trl.values = true := by
  decide +kernel
theorem c767trr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trr.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c767trl c767trr (by decide +kernel) c767trl_closed c767trr_closed
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 2) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 7742708667
noncomputable def c768tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f00031ffc03f3c00c0f3fc0003c03f0000000030000f0003f00
noncomputable def c768tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f803cf3fcc800f20c3f8ff3d3c0c80c3d000f4f03d3f0f4fc32
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c768t⟩
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tl.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tr.values = true := by
  decide +kernel
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 2) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 9022708667
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x798aaebad000176f22540798002bad000176e0a04002baede6000000008a040000008895000f76f2710f35d5d7db4000e0022710002800040800000000400f3580001003cd6015f6d00028aede60
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3cd60155dbcf35d5d576f00002bb707c0798aed5f201e6ebb57c80003aedc1f9af62abab78003d5d76ce9af6000ab7807980005a200000444e080003791382000e015db3a6bdbaaeade
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32676441005) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbb79575c02bd5d500aaeab85573aed15da00200010000), (unpackWindows 4 3 5 0x1e679ac0038000), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32676441005) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 14142708667
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f4f032000f7f0fc000c4f03d0c3f0f03cfc0f3f0000000030000c0f0f0fc
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc03ff3c3fff0ff0cffcf0fefc3fbf03e003c8f03e0c3f830ff
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 16702708667
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fe00ffcf03d3c0c800f20c0f00031000003000fc000003d
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 2) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 20542708667
noncomputable def c772tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc3cff0303c0fcf3f0fc0cf000fc0000003000fc0003fc0
noncomputable def c772tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3d3c0c8003d3c0f7f03dffff0003103ff03ffc3fff00f31
noncomputable def c772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c772tll c772tlr
noncomputable def c772trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fe0fffbf0fe0cff8f3fefc0f830fe033c8f3f23ffc8f0fe
noncomputable def c772trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ffffff8f0fffc3fcf3ff
noncomputable def c772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c772trl c772trr
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c772t⟩
theorem c772tll_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tll.values = true := by
  decide +kernel
theorem c772tlr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tlr.values = true := by
  decide +kernel
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c772tll c772tlr (by decide +kernel) c772tll_closed c772tlr_closed
theorem c772trl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trl.values = true := by
  decide +kernel
theorem c772trr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trr.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c772trl c772trr (by decide +kernel) c772trl_closed c772trr_closed
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 21822708667
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f4003103fc4003d0c0f033fc000003000fc0003ffc
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcfffe00ffc33ff0c3f8f0fe3c0c800f203fc8f3fe
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 85108687
noncomputable def c774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300f00fc030c0f00030000030003003300
noncomputable def c774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4031c0c4c31ccf0f3c30f3c3c0cf3f3c
noncomputable def c774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c774tll c774tlr
noncomputable def c774trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbf3d03cb0f230f7c3dfcc403dc0f4f3d
noncomputable def c774trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc3f338c03033b0ce333bc03
noncomputable def c774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c774trl c774trr
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c774t⟩
theorem c774tll_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tll.values = true := by
  decide +kernel
theorem c774tlr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tlr.values = true := by
  decide +kernel
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c774tll c774tlr (by decide +kernel) c774tll_closed c774tlr_closed
theorem c774trl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774trl.values = true := by
  decide +kernel
theorem c774trr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774trr.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c774trl c774trr (by decide +kernel) c774trl_closed c774trr_closed
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 88308687
noncomputable def c775tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc0c0f3f00c300cc0f00330000030003000f00
noncomputable def c775tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33313cc4c31f0c4331fcf0031f0f333c3cf3031
noncomputable def c775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c775tll c775tlr
noncomputable def c775trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233c8f3dfcf40f2f0f433d00f703d30f733d
noncomputable def c775trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc3f338c03033b0ce333bc03
noncomputable def c775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c775trl c775trr
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c775t⟩
theorem c775tll_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tll.values = true := by
  decide +kernel
theorem c775tlr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tlr.values = true := by
  decide +kernel
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c775tll c775tlr (by decide +kernel) c775tll_closed c775tlr_closed
theorem c775trl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775trl.values = true := by
  decide +kernel
theorem c775trr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775trr.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c775trl c775trr (by decide +kernel) c775trl_closed c775trr_closed
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 91508687
noncomputable def c776tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3cf0f333cc0f0cc0f300c3cfc033003c00c000003000f0030c0
noncomputable def c776tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d0cf4c3df0f733d00f4f31fcc4c3100c7031f0c703d
noncomputable def c776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c776tll c776tlr
noncomputable def c776trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038c0ef3cb0f233c800efccb3323ccbc32c0c8c320cc80f2
noncomputable def c776trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33c0cc03f00ff0333380cec338f0e0c3b30efc3bcce
noncomputable def c776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c776trl c776trr
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c776t⟩
theorem c776tll_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tll.values = true := by
  decide +kernel
theorem c776tlr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tlr.values = true := by
  decide +kernel
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c776tll c776tlr (by decide +kernel) c776tll_closed c776tlr_closed
theorem c776trl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776trl.values = true := by
  decide +kernel
theorem c776trr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776trr.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c776trl c776trr (by decide +kernel) c776trl_closed c776trr_closed
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 129908687
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2f00f0f2c0f40f233c8031c0c4c3c0000c00f0f003d
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 193908687
noncomputable def c778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbc03c3cb03203c8cf200f4031c0c4c3c0000c00f0f303d
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c778t⟩
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  decide +kernel
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 469108687
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ff0303c8c3d3cf40ce00c4c3c3cf03000000c003c0003d
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 472308687
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4f3c00c4cc00000c003c00c3c
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0c0f230f433d3cf40ce
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 475508687
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4f3c00c4cc00000c003c00c3c
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0c0f20cf4f3d0cc80ce
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 478708687
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc30c0ff030338f3d03cbc0300f4f3c00c4f000000c0030f0c3d
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 501108687
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf003133003c00000c003c00fc0
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f00ff03f30c0f230f433d3cf40fe
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 510708687
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f3c00c43313300fc00000c003c00c3c
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3fc0fcc30f0c0fe0cf4f3d03cbc03
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 533108687
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00c0f20038c0e30f00310000c0000f003d
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 536308687
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0f230380310000c0030f003d
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 539508687
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0f20038c0e00c403d0000c0030f0032
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 3137908687
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0f33c80f2c3cbcf200f4031c0c4c3c0000c00f0f303d
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 4417908687
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303ccf203cb0f2f3cb03dc0c403df0f00003000c3c00c7032
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 8257908687
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c0f2300fc0330f00310000c0000f003d
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 9537908687
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f2f00c0310000c0030f003d
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 21057908687
noncomputable def c792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f40f2f00c0fc0000c0030f0031
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  decide +kernel
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 725108687
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c00c433c30f3c3c3cf0f00fc03c000000c000c03cc0
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f33bc33fccc0f20338f3d30f7c3dfcf4cce
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 728308687
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc4f3c30f3c3cfcf3f003303c000000c003c03cc0
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfcf3333bccef0cff3d03c833d30f7c3d3cf40ce
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 731508687
noncomputable def c795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf4c3df0f40313cf3f3c00f4c3c3303cc03c000003003c00fc03c3c
noncomputable def c795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc33fcccccefc380cef33830e303bc0e03cbf3d00c83320038f0e
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c795t⟩
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  decide +kernel
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 789108687
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc7c313cf3c3c0cf3f3cf300f00fc03c000000c000c00c3c
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f0ccccef33bf3303c8f3dfcf4c3df3c403df0f40ce
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 792308687
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c4331fcf3c3c3cf0031f303f003303c000000c003c00c3c
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccfcf3f3380ce333bc33fcf433d3cf4c3df3c403df0f40f2
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 795508687
noncomputable def c798tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3303cc030f0f000000c00f003f00
noncomputable def c798tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f7f31fcf0031f0c7cf1
noncomputable def c798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c798tll c798tlr
noncomputable def c798trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e30383323cf7f3d00c80f2
noncomputable def c798trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccccce3c3bf0e033bcce
noncomputable def c798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c798trl c798trr
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c798t⟩
theorem c798tll_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tll.values = true := by
  decide +kernel
theorem c798tlr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tlr.values = true := by
  decide +kernel
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c798tll c798tlr (by decide +kernel) c798tll_closed c798tlr_closed
theorem c798trl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798trl.values = true := by
  decide +kernel
theorem c798trr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798trr.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c798trl c798trr (by decide +kernel) c798trl_closed c798trr_closed
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 853108687
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d00c403d3cf3c3c0cf3f3cf300f00fc03c000000c000c00c3c
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fccccf3f3380ce333bc33f0380f2f3cbc323cf7f3dfccbf0e
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 856308687
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d0cc403dfcf3c3c3cf0031f303f003303c000000c003c00c3c
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cff33333bf0e033bccef3cbf3203cbf3d0cf4f3df0cbc0e
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 859508687
noncomputable def c801tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3303cc030f0f000000c00f003f00
noncomputable def c801tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3dfcf003100f7c3d
noncomputable def c801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c801tll c801tlr
noncomputable def c801trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e30380f2f0c8332fccbcf2
noncomputable def c801trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccccce3c3bf0e033bcce
noncomputable def c801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c801trl c801trr
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c801t⟩
theorem c801tll_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tll.values = true := by
  decide +kernel
theorem c801tlr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tlr.values = true := by
  decide +kernel
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c801tll c801tlr (by decide +kernel) c801tll_closed c801tlr_closed
theorem c801trl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801trl.values = true := by
  decide +kernel
theorem c801trr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801trr.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c801trl c801trr (by decide +kernel) c801trl_closed c801trr_closed
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 3585908687
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcf2f0cf0f2c0f40f233cb031f3f0031f0f00003000c3c33f003d
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 4865908687
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7cfc00c7c3c0000c0030f0cfc
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0cf0f2c0f703203c8cf2
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 12545908687
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc403d33f0ffc00c4cc030f0f000000c000300f3c
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0ff33cc0ff03cf0ffccfcf303c8033f0cc00f
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 25345908687
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33100f4ffc3cf0cfc00c43c03f00f000000c003300c3c
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffc3f3ffcff3303cbc33f3cfc3f
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 1099508687
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3bc3303c800e033803d33f4c3c0000c0000c4032
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 1109108687
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cc3ce3ff40f2f0cc03d3cf00313c00000300030030f0cfd
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 1112308687
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33130f0f3c00c4cc00000c003c00fc0
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cc0f20cf4cfd3ff43ce
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 1115508687
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30f0f3c00c4cc00000c003c00fc0
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cc0f233f4ffd0cc83ce
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 1118708687
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf403103c4c3c0000c003c00f3c
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333ff40f20f38333
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 1128308687
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333f40f20ff80310000c0030f003d
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 1131508687
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfd30f00310000c00f00003d
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fe3ffbffe03f8cfe03c8c3ef0fbcfe
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 1141108687
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf003133003c00000c003c00fc0
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cc0f20cf4cfd3ff43fe
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 1173108687
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0cf0f3c00c4f000000c000c00c3c
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfc3333383ce3f3bf33
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 1176308687
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33f380f2333bc3300f4f3c00c4f000000c0030f033d
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 1179508687
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccfce0c38ccef0cc03200c403d30f00003000f003cf00f2
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 8897908687
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0cf0f3c00c4f000000c000c00c3c
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffccccf0f3fcf3f0cff3333ccff3
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 10177908687
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccffccc0f2f0cfcf300f4f3c00c4f000000c0030f033d
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 21697908687
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00f40f2f0cc3fc0000c0030f0031
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 18049908787
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c403dc0f7c3c0000c0030f0031
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcc3f33cbcf2f00fc3f
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 18113908787
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f7032f0f00310000c0030f3031
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcc3f33cbcf2f00fc3f
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 18305908787
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03cbc0330fc0310000c0030f003d
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 18945908787
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c803100f4cfc0000c0030f3cfc
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 1029268487
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4fc0003030c0300cc00000c003c003c0
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f33cf40f200f4c3d0cf40ce
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 91668487
noncomputable def c825tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3031fc30031f033cc0003030c0300f00fc03c000000c000c00cc0
noncomputable def c825tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf4f3df0f703d30f433df3c7f3133c7331f0c43313cc403d
noncomputable def c825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c825tll c825tlr
noncomputable def c825trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0e003b00e33c80f2c3cbcf23cc8332ccc8c3200cb032f0cbf32
noncomputable def c825trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c30c0c003c00f30333380cec338f0e0c3b30efc3bcce
noncomputable def c825tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c825trl c825trr
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c825t⟩
theorem c825tll_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tll.values = true := by
  decide +kernel
theorem c825tlr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tlr.values = true := by
  decide +kernel
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c825tll c825tlr (by decide +kernel) c825tll_closed c825tlr_closed
theorem c825trl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825trl.values = true := by
  decide +kernel
theorem c825trr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825trr.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c825trl c825trr (by decide +kernel) c825trl_closed c825trr_closed
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 155668487
noncomputable def c826tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c4c31fc33c0c3c30031f303f003303c000000c003c00c0c
noncomputable def c826tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333d3cf7c3dc0f4c3d0cf4cf1f3c7f310cc4f3103c403d
noncomputable def c826tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c826tll c826tlr
noncomputable def c826trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2003b0f2fcc80f233c8332ccc8c3200cb032f0c8f32
noncomputable def c826trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30fccec338ccec00cf0efc3830e303bc0ecc380ce
noncomputable def c826tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c826trl c826trr
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c826t⟩
theorem c826tll_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tll.values = true := by
  decide +kernel
theorem c826tlr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tlr.values = true := by
  decide +kernel
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c826tll c826tlr (by decide +kernel) c826tll_closed c826tlr_closed
theorem c826trl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826trl.values = true := by
  decide +kernel
theorem c826trr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826trr.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c826trl c826trr (by decide +kernel) c826trl_closed c826trr_closed
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 219668487
noncomputable def c827tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c7c31fc30031c0c7f00f303c000000c003c03c0c
noncomputable def c827tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cbc3d3cf7f3d00f703dfcc4cf1f3c4c3d
noncomputable def c827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c827tll c827tlr
noncomputable def c827trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e33cbcf2003bf3203cb332f0c83323ccb0f2
noncomputable def c827trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cccef33b003fc380ce0c3b30e3c3b0ce
noncomputable def c827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c827trl c827trr
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c827t⟩
theorem c827tll_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tll.values = true := by
  decide +kernel
theorem c827tlr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tlr.values = true := by
  decide +kernel
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c827tll c827tlr (by decide +kernel) c827tll_closed c827tlr_closed
theorem c827trl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827trl.values = true := by
  decide +kernel
theorem c827trr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827trr.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c827trl c827trr (by decide +kernel) c827trl_closed c827trr_closed
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 283668487
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303dcc0f4003dcc3c7f0f1c00f40031c00c4f00c000003000fc03030f1
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30003f000fc0ce0033b00ce0000c00f2c03c8f332c0ccbc332fcccbc0f2
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 2) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 411668487
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf4c3df0f4cf130c4f3100f7f0cf303c0c3c000003003c00fc00031
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00f303333bf0e033bcce0c38c0ef0380f200c83320038f0e
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 475668487
noncomputable def c830tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc33cc0f030f000000c00f003f00
noncomputable def c830tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f7f3130c7c313cc4cf1
noncomputable def c830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c830tll c830tlr
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0cccefc380cef33830e303bc0e03cbf3d00c83320038f0e
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c830t⟩
theorem c830tll_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tll.values = true := by
  decide +kernel
theorem c830tlr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tlr.values = true := by
  decide +kernel
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c830tll c830tlr (by decide +kernel) c830tll_closed c830tlr_closed
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 539668487
noncomputable def c831tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f303c0cfc30f000000c00f003f00
noncomputable def c831tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00f4c3df0f4cf1f0c4f31fcc7cf1
noncomputable def c831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c831tll c831tlr
noncomputable def c831trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0efcc80f2003833200c8c32f0c8f32
noncomputable def c831trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3f33b003cc0c0ce0c38f0efc38cce
noncomputable def c831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c831trl c831trr
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c831t⟩
theorem c831tll_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tll.values = true := by
  decide +kernel
theorem c831tlr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tlr.values = true := by
  decide +kernel
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c831tll c831tlr (by decide +kernel) c831tll_closed c831tlr_closed
theorem c831trl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831trl.values = true := by
  decide +kernel
theorem c831trr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831trr.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c831trl c831trr (by decide +kernel) c831trl_closed c831trr_closed
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 731668487
noncomputable def c832tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c4f0c3033c0cfc33f003303c000000c003c03cc0
noncomputable def c832tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf433d30f7c3dccf7cf100f7f31f0c4f3133c703d
noncomputable def c832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c832tll c832tlr
noncomputable def c832trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xec038cf203cb0f2f3cb3323ccbc32c0c8c320ccbf32
noncomputable def c832trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf0f3333bccec0cff0e033b30ef03830e3c3b0ce
noncomputable def c832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c832trl c832trr
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c832t⟩
theorem c832tll_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tll.values = true := by
  decide +kernel
theorem c832tlr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tlr.values = true := by
  decide +kernel
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c832tll c832tlr (by decide +kernel) c832tll_closed c832tlr_closed
theorem c832trl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832trl.values = true := by
  decide +kernel
theorem c832trr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832trr.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c832trl c832trr (by decide +kernel) c832trl_closed c832trr_closed
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 795668487
noncomputable def c833tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c7c31fc30031c0c7f00f303c000000c003c03c0c
noncomputable def c833tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cbc3d3cf7f3d00f703dfcc4cf1f3c4c3d
noncomputable def c833tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c833tll c833tlr
noncomputable def c833trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e33cbcf2003bf3203cb332f0c83323ccb0f2
noncomputable def c833trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccccef33b033fc380ce0c3b30e3c3b0ce
noncomputable def c833tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c833trl c833trr
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c833t⟩
theorem c833tll_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tll.values = true := by
  decide +kernel
theorem c833tlr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tlr.values = true := by
  decide +kernel
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c833tll c833tlr (by decide +kernel) c833tll_closed c833tlr_closed
theorem c833trl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833trl.values = true := by
  decide +kernel
theorem c833trr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833trr.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c833trl c833trr (by decide +kernel) c833trl_closed c833trr_closed
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 859668487
noncomputable def c834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c7c31fc30031c0c7f00f303c000000c003c03c0c
noncomputable def c834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cbc3d3cf7f3d00f703dfcc4cf1f3c4c3d
noncomputable def c834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c834tll c834tlr
noncomputable def c834trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e33cbcf2003bf3203cb332f0c83323ccb0f2
noncomputable def c834trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccccef33b033fc380ce0c3b30e3c3b0ce
noncomputable def c834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c834trl c834trr
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c834t⟩
theorem c834tll_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tll.values = true := by
  decide +kernel
theorem c834tlr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tlr.values = true := by
  decide +kernel
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c834tll c834tlr (by decide +kernel) c834tll_closed c834tlr_closed
theorem c834trl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trl.values = true := by
  decide +kernel
theorem c834trr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trr.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c834trl c834trr (by decide +kernel) c834trl_closed c834trr_closed
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 923668487
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff033f00cc00f20033b30330c0f430f1000f4f00c000003000000c40332
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 2) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 1051668487
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c4003d3fc3000310c3c4ffc03c030f0c00000030003cf00f30c
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f3f3fcfc033f03cfccf3003c800ce0ccf43f3d00cc80cce
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 2) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 1115668487
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33b03330f433203c8cf1f3c7c0c0000c0000c403d
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 1179668487
noncomputable def c838tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc3000313c030fc0c3cc30fc003cc00f0000000030000f000ff00
noncomputable def c838tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f7fcfdff0f7f33dffcf4303dfc0f43cf10f0c430f1000f43c3d
noncomputable def c838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c838tll c838tlr
noncomputable def c838trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3800ce3ffc80c0e0cc38f0f23f3c80332ffff40032003c8f3f2
noncomputable def c838trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f3f3fcfcf33f03cfccf3f00cfcc333f338f3ce3ff3bc333
noncomputable def c838tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c838trl c838trr
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c838t⟩
theorem c838tll_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tll.values = true := by
  decide +kernel
theorem c838tlr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tlr.values = true := by
  decide +kernel
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c838tll c838tlr (by decide +kernel) c838tll_closed c838tlr_closed
theorem c838trl_closed : every (GhostNGram.checkLocal c838M c838S 2) c838trl.values = true := by
  decide +kernel
theorem c838trr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838trr.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c838trl c838trr (by decide +kernel) c838trl_closed c838trr_closed
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 2) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 91668687
noncomputable def c839tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf0031f0f3cc0c0f333cfc033003c00c000003000f0030c0
noncomputable def c839tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3d00cbc3dc0f4c3d3cf4cf1f3c4f3130c7c31fcc403d
noncomputable def c839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c839tll c839tlr
noncomputable def c839trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc0e0038cf2f3cb00e03c8f32fcc833230cbc32cccb0f2
noncomputable def c839trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cf03300fc03fc0f0ce333bf0ecc38f0e033bcce
noncomputable def c839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c839trl c839trr
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c839t⟩
theorem c839tll_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tll.values = true := by
  decide +kernel
theorem c839tlr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tlr.values = true := by
  decide +kernel
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c839tll c839tlr (by decide +kernel) c839tll_closed c839tlr_closed
theorem c839trl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839trl.values = true := by
  decide +kernel
theorem c839trr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839trr.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c839trl c839trr (by decide +kernel) c839trl_closed c839trr_closed
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 155668687
noncomputable def c840tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c4c31fcf3c3c3cf0031f303f003303c000000c003c00c3c
noncomputable def c840tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333d3cf7c3dc0f4c3d0cf4cf1f3c7f31ccc4f31c3c403d
noncomputable def c840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c840tll c840tlr
noncomputable def c840trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2003b0f2fcc80f233c8332ccc8c3200cb032f0c8f32
noncomputable def c840trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30fccec338ccef00cf0efc3830e303bc0ecc380ce
noncomputable def c840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c840trl c840trr
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c840t⟩
theorem c840tll_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tll.values = true := by
  decide +kernel
theorem c840tlr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tlr.values = true := by
  decide +kernel
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c840tll c840tlr (by decide +kernel) c840tll_closed c840tlr_closed
theorem c840trl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840trl.values = true := by
  decide +kernel
theorem c840trr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840trr.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c840trl c840trr (by decide +kernel) c840trl_closed c840trr_closed
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 219668687
noncomputable def c841tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c7c31fcf0031c0c7f00f303c000000c003c03c3c
noncomputable def c841tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cbc3d3cf7f3d00f703dfcc4cf1f3c4c3d
noncomputable def c841tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c841tll c841tlr
noncomputable def c841trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e33cbcf2003bf3203cb332f0c83323ccb0f2
noncomputable def c841trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cccef33bc03fc380ce0c3b30e3c3b0ce
noncomputable def c841tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c841trl c841trr
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c841t⟩
theorem c841tll_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tll.values = true := by
  decide +kernel
theorem c841tlr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tlr.values = true := by
  decide +kernel
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c841tll c841tlr (by decide +kernel) c841tll_closed c841tlr_closed
theorem c841trl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841trl.values = true := by
  decide +kernel
theorem c841trr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841trr.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c841trl c841trr (by decide +kernel) c841trl_closed c841trr_closed
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 283668687
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f40332c00f7f0f1000f4303d0c3c40031c00c4f03c000003000fc0f330f1
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c003fc00c0003c033bc0cec000f00f2f03cbf332f0cc8f332003c800ce
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 2) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 411668687
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33bc0330f433203c803133c4c3c0000c00f0f003d
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 475668687
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf4c3df0f4cf130c4f3100f7f3cf303c3c3c000003003c00fc00031
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ff03333bf0e033bcce0c38c0ef0380f200c83320038f0e
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 539668687
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf4c3df0f4cf130c4f3100f7f3cf303c3c3c000003003c00fc00031
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ff03333bf0e033bcce0c38c0ef0380f200c83320038f0e
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 731668687
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf4c3df0f4cf130c4f3100f7f3cf303c3c3c000003003c00fc00031
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cff33333bf0e033bcce0c38c0ef0380f200c83320038f0e
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 795668687
noncomputable def c847tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3cc0f0f0f000000c00f003f00
noncomputable def c847tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7cf100f7f3130c7c313cc4cf1
noncomputable def c847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c847tll c847tlr
noncomputable def c847trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e30383323cf7f3d00c80f2
noncomputable def c847trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccccce3c3bf0e033bcce
noncomputable def c847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c847trl c847trr
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c847t⟩
theorem c847tll_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tll.values = true := by
  decide +kernel
theorem c847tlr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tlr.values = true := by
  decide +kernel
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c847tll c847tlr (by decide +kernel) c847tll_closed c847tlr_closed
theorem c847trl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847trl.values = true := by
  decide +kernel
theorem c847trr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847trr.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c847trl c847trr (by decide +kernel) c847trl_closed c847trr_closed
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 859668687
noncomputable def c848tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f303c3cfcf0f000000c00f003f00
noncomputable def c848tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00f4c3df0f4cf1f0c4f31fcc7cf1
noncomputable def c848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c848tll c848tlr
noncomputable def c848trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ef3c800e303bf3200cbc320cc80f2
noncomputable def c848trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccccce3c3bf0e033bcce
noncomputable def c848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c848trl c848trr
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c848t⟩
theorem c848tll_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tll.values = true := by
  decide +kernel
theorem c848tlr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tlr.values = true := by
  decide +kernel
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c848tll c848tlr (by decide +kernel) c848tll_closed c848tlr_closed
theorem c848trl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848trl.values = true := by
  decide +kernel
theorem c848trr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848trr.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c848trl c848trr (by decide +kernel) c848trl_closed c848trr_closed
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 923668687
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcef0ccc3d0cc80f200c4cf10000c00f0f003d
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 1115668687
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303d0fcf43cf10fcc430f1000f4f03c3fcf0f3c00000030003ff000031
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcffff30cf383fcefc0cc0f0e0033803323fff40c32003c80cce
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 1179668687
noncomputable def c851tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3c3cc00ff003c0f03c000000030003c000fc00
noncomputable def c851tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3d0f3c4003d0c0f43c313fcf000310c0c430f1
noncomputable def c851tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c851tll c851tlr
noncomputable def c851trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3ce00338f0ce3f338330e00cc800f2030383f0e
noncomputable def c851trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcffcf3fcfcfff33fc0cffc33fcccff0f3
noncomputable def c851tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c851trl c851trr
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c851t⟩
theorem c851tll_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tll.values = true := by
  decide +kernel
theorem c851tlr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tlr.values = true := by
  decide +kernel
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c851tll c851tlr (by decide +kernel) c851tll_closed c851tlr_closed
theorem c851trl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851trl.values = true := by
  decide +kernel
theorem c851trr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851trr.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c851trl c851trr (by decide +kernel) c851trl_closed c851trr_closed
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 158868427
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0c0cc3d03c403d03c8c0c00c4c000003000f000c31
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 158868467
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f1000c73031003c4300c0000030003c003300c
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333033033803030cc0c00f20c0f7303d300c800ce
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 158868487
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f4303dc03c4c0f1000f40031c00c4300c000003000cc03000f1
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f330300c0f030330c0f00ce30338c0f2003cb00f200338c003
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 2) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 158868627
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0c03d30f40f230f00310000c00f0000f1
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 222868407
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f2033803d0000c0000c4c3d
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 1566868407
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce0c0c0c300f4c3d0000c0000c40f2
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 2846868407
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce0c0c0c300f4c3d0000c0000c40f2
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 4126868407
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3003c0ce00c80f20c0cc3100f7c000000c0000c4c3d
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 10526868407
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3003c0ce00c80f20c0cc3100f7c000000c0000c4c3d
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 14366868407
noncomputable def c861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce0c0c0c300f4c3d0000c0000c40f2
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c861t⟩
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  decide +kernel
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 15646868407
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f03c80ce0c0cc3100f7c000000c0000c4c3d
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 16926868407
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3df0f4c3200c7c310000c00f00003d
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc03f0cfcf3ff338303f3c80ce33380c3
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 542868407
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c0f20338f3d00f4c3d00c8c31f3000313c000003003c00fc00f31
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 798868467
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f1000c730310c3c4f00c0000030003c003f00c
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f333f033803333cccc00f20c0f7303df00c800ce
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 2) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 798868487
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f1000c730310c3c4f00c0000030003c003f00c
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f333f00cc03333cccc00ce0c0f7303d003cbc0ce
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 2) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 798868527
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33833300f4c3d03cbc0c00c400c0000c003030cf1
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 798868547
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc3d03c80ce00c4cf10000c00f03003d
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 798868727
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03c03f00f000000c003303c3c
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0ccc33d3cf40f23fc403d00c433133c4c3d
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 798868747
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0ce0f38ffd30f4cfd03c8ff100c4cf1f3f00003003c3cfff003d
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 2142868407
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d00c433100f40c00000c003c00cc0
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0338cce0ccc0f20cf4f3dfcf4cf2
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 4702868407
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc30f33c80ce3338c3df0f40310000c0000f40f2
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 5982868407
noncomputable def c873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3038cf2f3c80f2f0f4c32c3cb03df0c403d00c40003003c00c0c4c3d
noncomputable def c873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3f00fc3cc00f0c3ff33ccccf3300cf0ce333bcce0ccc0f3
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c873t⟩
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tl.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tr.values = true := by
  decide +kernel
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 8542868407
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f333833333cbf3d03c80cef0f403d30f4f000000c0000c4f3d
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 9822868407
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f333833333cbf3d03c80cef0f403d30f4f000000c0000c4f3d
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 11102868407
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf403130c4f313c03f000000c00f003cc0
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0ce333833300c80f2f0f4f3dfcf4cf2
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 14942868407
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f4cc00000c003c00031
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce0ccccf23cf7f3d03c80ce
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 17502868407
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33f33c80ce3338c3df0f40310000c0000f40f2
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 18782868407
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbc0ef0f7c3203cbc3100f7c000000c0000c4c3d
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0ccccf3333bccef0cfcf3
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 21342868407
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d00c433100f40c00000c003c00cc0
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0338cce0ccc0f20cf4f3dfcf4cf2
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 23902868407
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f333833333cbf3d03c80cef0f403d30f4f000000c0000c4f3d
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 25182868407
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d30f7c3d3cf40310000c003c0003d
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0ccc0f300fc0ce33c8c0e3c38cce
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 2206868407
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc7c310cc40313303cc030c40c03c03f00f000000c000c00cc030c0
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3ccf3f338333f03c0cefcf40f20cf403d30f7c3d3cf4cce
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 4766868407
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2c3c8cf2c0c8c3df0f40f200f703130c7c000000c0000c703d
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3fcf3f03f30ffccf3333ccfccec338cce0ccccf3
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 11166868407
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cc00f03380f2303833330f4c3100f7c000000c0000c4032
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 15006868407
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433d00c403d30f7f003303c000000c003c03cc0
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfccf3f0fc33f333bccefcf40f20338333
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 17566868407
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3df0f7c3200c7c310000c00f00003d
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff338333f3c80ce3338cf3
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 22686868407
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fccf30f383333fcc0f233f4ffd00f4000300003130f40ce
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 1118868427
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033f00c303cc0f00330000030003000f00
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccf3d03c80ce03c403d00c4c313cc4c3d
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 1118868467
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfdcc3f40cfdcfcf7303dcccf430fd000f40031033c4330c0000030000fc30303d
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc3f3300ccc03ce30f38333330338c3f200338ccf2003c8c0f200fc8ccce
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212221) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 2) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212221) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 1118868627
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0f20338c3d03c403d3cf4f3cf300c3c3c000003003c00fc00031
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 1118868687
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf40f100f4c3d30f0f3c0000c003c00031
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30ccff33f3cc3ce3ff40f2033bc33
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 1061268487
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3030f0c00c4cc00000c003c00fc0
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cc0fe0cf4f3d03cb033
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 7726868567
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8c0f30f403203c803130c7c000000c00003003d
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 24558868407
noncomputable def c895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0fe0f0cc3f00f4c3d0000c0000c40f2
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c895t⟩
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  decide +kernel
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 25198868407
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe03c80fe33f803d0000c0000c4c3d
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part048
