import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c2172M : Machine 4 := unpackMachine4 20494692677
noncomputable def c2172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fd003c40ff103ff0303c0cff03ffc0ffc0f3f003fc0f0f0000c3f0300cfc0fff0
noncomputable def c2172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cffff0ffccffff03ffc03f303fcc3ff0ff3833ce3cf38f03203ff43ffd3c338ffce
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2172t⟩
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172tl.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172tr.values = true := by
  decide +kernel
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 21774692677
noncomputable def c2173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef33bcfdf3c4cfdf0c80f13ff3ffcf0f0030f0c0c3c0ff0cf1
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2173t⟩
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  decide +kernel
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 23054692677
noncomputable def c2174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef338cf2f3f7c32f3c80f13ff3ffcf0f0030f0c0c3c0ff0cfd
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2174t⟩
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  decide +kernel
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 1326692677
noncomputable def c2175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0c3c00c3030f0c3c3c
noncomputable def c2175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3fbcfd33c7cf133f7c32
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2175t⟩
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  decide +kernel
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 2606692677
noncomputable def c2176tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c0cff3f3f03ffc3fff03c3c3f0f0000c33030fc0c0f3f0
noncomputable def c2176tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f400f1f00f7c0fd3fff3fffcfcff00ffc0fff3c031
noncomputable def c2176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c2176tll c2176tlr
noncomputable def c2176trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fe0cffbfffd3c0c8f0fef3ff43ffd0cff4f3fdfcff4fffd
noncomputable def c2176trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ff0cf3cf3ff3cfffffbf00ffcff83ffe3fff8f0cf
noncomputable def c2176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c2176trl c2176trr
noncomputable def c2176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c2176tl c2176tr
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2176t⟩
theorem c2176tll_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tll.values = true := by
  decide +kernel
theorem c2176tlr_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tlr.values = true := by
  decide +kernel
theorem c2176tl_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c2176tll c2176tlr (by decide +kernel) c2176tll_closed c2176tlr_closed
theorem c2176trl_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176trl.values = true := by
  decide +kernel
theorem c2176trr_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176trr.values = true := by
  decide +kernel
theorem c2176tr_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c2176trl c2176trr (by decide +kernel) c2176trl_closed c2176trr_closed
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c2176tl c2176tr (by decide +kernel) c2176tl_closed c2176tr_closed
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 3886692677
noncomputable def c2177tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7a9f3aceaa0ad78071aa87a9f1aceaa0ad7c6b3aa8000a000123000280716a400000000600a9380001807a8e0000601ea78071aa8
noncomputable def c2177tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x53d559d66f54f50e359bd6bd438d66f40568e359bd0152000e2754f5000389d000b1acdad0002ceb36b40000000ca05af5000389d
noncomputable def c2177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745125132968) c2177tll c2177tlr
noncomputable def c2177trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15a38d5f3805680037c653d438d5f39af50e357ce6bd40000e094f500037c6015b59d66f4054800038253d40000e09af500037c6
noncomputable def c2177trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b5f3acd55dea7c6b35572b5f1acd55dea7ceb35572b5e000143dea780715576bd559d5f38056d6757ce7a9e000143cad78071557
noncomputable def c2177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1440246880206) c2177trl c2177trr
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852563741117) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x159d471aceb38d6601c40018000), (unpackWindows 8 3 5 0x2b5ef53c056b5ea53d402a40028000), c2177t⟩
theorem c2177tll_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177tll.values = true := by
  decide +kernel
theorem c2177tlr_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177tlr.values = true := by
  decide +kernel
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745125132968) c2177tll c2177tlr (by decide +kernel) c2177tll_closed c2177tlr_closed
theorem c2177trl_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177trl.values = true := by
  decide +kernel
theorem c2177trr_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177trr.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1440246880206) c2177trl c2177trr (by decide +kernel) c2177trl_closed c2177trr_closed
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852563741117) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 7726692677
noncomputable def c2178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc0ff0c8cfdf3f4cfefff03fc3ff0c3c00c3c30f0f00f1
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2178t⟩
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  decide +kernel
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 14126692677
noncomputable def c2179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0ffc3233f7cfd33f8ffcfff0c3c00c3c300ff00f1
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2179t⟩
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  decide +kernel
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 15406692677
noncomputable def c2180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0c8cfdf3f4cfef0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2180t⟩
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  decide +kernel
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 16686692677
noncomputable def c2181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0ffc3233f7cfd33f8ffcfff0c3c00c3c300ff00f1
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2181t⟩
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  decide +kernel
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 21806692677
noncomputable def c2182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0ffc3233f7cfd33f8ffcfff0c3c00c3c300ff00f1
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2182t⟩
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  decide +kernel
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 23086692677
noncomputable def c2183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0ffc3233f7cfd33f8ffcfff0c3c00c3c300ff00f1
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2183t⟩
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  decide +kernel
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 1294700677
noncomputable def c2184tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3bb62f232a000048c8cb6000123232d80778b4da4e0000602325000018000000000600a938000180a24e0000600002800048c
noncomputable def c2184tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ca801dda965448003b9d96d2000ee7400280776a5000176bca040000eed795cc723bb62f371c8eed8bc0000000ca040548003b9d
noncomputable def c2184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763580307644) c2184tll c2184tlr
noncomputable def c2184trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c643bb5fb4b190eeddd1cc643bb77477190eeddd1016376bf326398ddafcc92c64000f6a73190003da9dc64000f6a65b8ddafcc9
noncomputable def c2184trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcc64000e97e5b8800395edc64000143cb190003a5f96d20000e080588077936dc643bb5fb4054800038295120000e0a3988077936
noncomputable def c2184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3511419852781) c2184trl c2184trr
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2417395988133) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bb40018000), (unpackWindows 16 3 5 0x8cb7b8e731c96398ca9b8cb319163296e31cc4058cb69951202a40028000), c2184t⟩
theorem c2184tll_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tll.values = true := by
  decide +kernel
theorem c2184tlr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tlr.values = true := by
  decide +kernel
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763580307644) c2184tll c2184tlr (by decide +kernel) c2184tll_closed c2184tlr_closed
theorem c2184trl_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184trl.values = true := by
  decide +kernel
theorem c2184trr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184trr.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3511419852781) c2184trl c2184trr (by decide +kernel) c2184trl_closed c2184trr_closed
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2417395988133) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 2574700677
noncomputable def c2185tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x152000ee765b88003b9d8ca800016340000003281000176bca040000eed7952c723bb62f232d80008ac000a3bb62f3713800018000000000600a938000180000a000123331c8eed8bc
noncomputable def c2185tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb190003a5fcc64000e97c058807793601520000e0a5b880003828e6201de4db319000bdd12c643bb5fb6398ddafcc98cb601ddb14058ddafcc92c64002f7473190eed7ed
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671577765) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bb40018000), (unpackWindows 11 3 5 0x1196f31c9639cc6458ca5b8c731016202a40028000), c2185t⟩
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tl.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tr.values = true := by
  decide +kernel
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671577765) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 7694700677
noncomputable def c2186tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f0ff3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c2186tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f40ff10c3f4f0fd0cff03ffcfffc0303c0f0f000f1
noncomputable def c2186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c2186tll c2186tlr
noncomputable def c2186trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff323c338f0323f0c8f33203ff43ffd00ff433fd3cff4fffd
noncomputable def c2186trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f3fc0cff333fc3cff303fc30f3cf38ffcef003fcf0f
noncomputable def c2186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c2186trl c2186trr
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2186t⟩
theorem c2186tll_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tll.values = true := by
  decide +kernel
theorem c2186tlr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tlr.values = true := by
  decide +kernel
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c2186tll c2186tlr (by decide +kernel) c2186tll_closed c2186tlr_closed
theorem c2186trl_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186trl.values = true := by
  decide +kernel
theorem c2186trr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186trr.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c2186trl c2186trr (by decide +kernel) c2186trl_closed c2186trr_closed
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 8974700677
noncomputable def c2187tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf103fc4f3310fff0f0313fcc7fff00c0f3f0f0000c3f030fcfc033fc
noncomputable def c2187tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3cff3f3fc00f3cf38ffcef033cfffd3c0c80ffd0cff4f3fd0fff4f0ce
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2187t⟩
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tl.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tr.values = true := by
  decide +kernel
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 10254700677
noncomputable def c2188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fd3cff40ff10fff000f13c3f7fff00c0f3f0f0000c3f030fcfc033fc
noncomputable def c2188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f3fcfcf3ff3bc00ff033cff323c338f0320fff4fffd3ccc8f3ce
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2188t⟩
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tl.values = true := by
  decide +kernel
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tr.values = true := by
  decide +kernel
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 14094700677
noncomputable def c2189tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3aada540548003a9dbbee3aadf900000003281000155b4a05f09800048c000a3aaded2693800018000000000600a938000180000a0001230afb8eab7e4
noncomputable def c2189tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2be0000e75eef800039d784d20000e08057807582e7dde01d60b8af80eabccdbbe03aaf334057d579bc1000a01d5695f0980755a57ddf55e6f040548000382
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2281835608733) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3aac0018000), (unpackWindows 11 3 5 0x177dcafbbe13bbe057c1f7780af84d202a40028000), c2189t⟩
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tl.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tr.values = true := by
  decide +kernel
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2281835608733) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 20494700677
noncomputable def c2190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff13c3f433fc0fff000f13cfc0fff0000c3f0303c3c0303c
noncomputable def c2190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc03ff03ffc3ff3c338f3ce03ff43ffd3c0c8ffce
noncomputable def c2190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2190tl c2190tr
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2190t⟩
theorem c2190tl_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tl.values = true := by
  decide +kernel
theorem c2190tr_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tr.values = true := by
  decide +kernel
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2190tl c2190tr (by decide +kernel) c2190tl_closed c2190tr_closed
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 1326700677
noncomputable def c2191tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x233a00778b4000a000123233a000048c8cf60001233693800018000000000600a938000180a24e00006023350000180
noncomputable def c2191tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x65af2818ce8fcb62f00000003281000176bca0633a0eed8bc8ce8d7e62d233db5f98b4000a3bb62f0002bf2d8bc
noncomputable def c2191tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2421690955956) c2191tlll c2191tllr
noncomputable def c2191tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29198003da98ce801dda9633d80776a52c66000f6a67b48003b9d0000fcb5e540548003b9d9d12000ee7400280776a5
noncomputable def c2191tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9d2396bf3367b8ddafccd016396bf334058ddafccd000ad7e5b1633a35f96c58cf6d7e5b16748ddafccd
noncomputable def c2191tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3786416340393) c2191tlrl c2191tlrr
noncomputable def c2191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15652757) c2191tll c2191tlr
noncomputable def c2191trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37198eed7eddc66fcb7744b198eed7eda4663bb5fb4b19bf2ddd12c663bb77469198eeddd1dc663bb7746919bf2ddd1
noncomputable def c2191trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x162d7e66d805880779b69d2201de6da7448000382a466fcb5fb7719bf2d7ed01520000e0a7b48000382
noncomputable def c2191trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762825594861) c2191trll c2191trlr
noncomputable def c2191trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29198eeda3f9ee396be79a919800050fdc66000143e7b8ddaf9e69d22000e77a7b880039de9d2376be79a748e5af9e6
noncomputable def c2191trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa46796be99e919ddafa672c6796be99e9198003a5fa466fcb68ff719bf2da3f2c66000e97cb19ddafa67
noncomputable def c2191trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3786431978047) c2191trrl c2191trrr
noncomputable def c2191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2699577760182) c2191trl c2191trr
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2729692560589) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6bf201df2d7ddaf7e5a3bb40018000), (unpackWindows 13 3 5 0x467b8ce9b8ce91996339ee33a44058cf699d1202a40028000), c2191t⟩
theorem c2191tlll_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tlll.values = true := by
  decide +kernel
theorem c2191tllr_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tllr.values = true := by
  decide +kernel
theorem c2191tll_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2421690955956) c2191tlll c2191tllr (by decide +kernel) c2191tlll_closed c2191tllr_closed
theorem c2191tlrl_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tlrl.values = true := by
  decide +kernel
theorem c2191tlrr_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tlrr.values = true := by
  decide +kernel
theorem c2191tlr_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3786416340393) c2191tlrl c2191tlrr (by decide +kernel) c2191tlrl_closed c2191tlrr_closed
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15652757) c2191tll c2191tlr (by decide +kernel) c2191tll_closed c2191tlr_closed
theorem c2191trll_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191trll.values = true := by
  decide +kernel
theorem c2191trlr_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191trlr.values = true := by
  decide +kernel
theorem c2191trl_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762825594861) c2191trll c2191trlr (by decide +kernel) c2191trll_closed c2191trlr_closed
theorem c2191trrl_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191trrl.values = true := by
  decide +kernel
theorem c2191trrr_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191trrr.values = true := by
  decide +kernel
theorem c2191trr_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3786431978047) c2191trrl c2191trrr (by decide +kernel) c2191trrl_closed c2191trrr_closed
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2699577760182) c2191trl c2191trr (by decide +kernel) c2191trl_closed c2191trr_closed
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2729692560589) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 2606700677
noncomputable def c2192tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x196bca040006daf2818d7a3cb633235ebf6d8cc0000000ca0635e80008ac000a3cb62f3b13800018000000000600a938000180000a0001230002bf6d8bc
noncomputable def c2192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x235eb5fb6c5016396bf75635b3f6d9bd8d7a01e5b14002b5fb6c5af62000f27400280796a500003cb5e540003f6d7950152000f27635b0f2d9bd
noncomputable def c2192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2429609313677) c2192tll c2192tlr
noncomputable def c2192trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c6afdb5fd7b1abf6d7f5ec6bb6cfb64b1a8f2d7f5ec6a3cb5fd4b1ae5b3ed9ec6b96cfb64b1a800bed90163b6bf756bd8edafdd5ec6a002fb64b1aedb3ed9
noncomputable def c2192trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb1aedafb6fec6bb6bedbfb1a8003b672c6b96bedbfb1ae5afb6f0162d7eeadabd8b5fbab6af620000e080588079ab6af6201e6ad8b1a8003b67
noncomputable def c2192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796930) c2192trl c2192trr
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013160402389) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6bf601e76d7e5af7eda3cb40018000), (unpackWindows 8 3 5 0x8d7bd8d4b1ad7b1016202a40028000), c2192t⟩
theorem c2192tll_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tll.values = true := by
  decide +kernel
theorem c2192tlr_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tlr.values = true := by
  decide +kernel
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2429609313677) c2192tll c2192tlr (by decide +kernel) c2192tll_closed c2192tlr_closed
theorem c2192trl_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192trl.values = true := by
  decide +kernel
theorem c2192trr_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192trr.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796930) c2192trl c2192trr (by decide +kernel) c2192trl_closed c2192trr_closed
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013160402389) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 7726700677
noncomputable def c2193tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x2bef95d56b7d4000afaaeb2bc47df2faaeb2bc4000af5aeb2bc4000af00072bc47df2f00072bc47df2f5aeb2bc4000055d56b7b42bef90000048ccbef90000048cbe5270000018000000000001800152700000180000050000048c0000500eab7b4
noncomputable def c2193tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xcbef95aeab5bd000055aeab5bd2bef95aeab5bd2bef9000755a57df2900003a9d00005000755a5cbef9000755a50000000eab695000001d56d281000005d56b69500000000032812bef900eab7d4cbef900eab7d400000aad6d281000a900003a9d
noncomputable def c2193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3587677942626260) c2193tll c2193tlr
noncomputable def c2193trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xafaaeab8ae000af5aeab8ae7df2f5aeab8ae000a900000382015f700eabae5be5f700eabae57df2900000382015f75d56bae5000af1d5755dd7df2f1d5755dd000afaad755dd2bef9aaeab5bdcbef9aaeab5bd7df2faad755ddbe5f75d56bae5
noncomputable def c2193trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x15f100003957be5f100003957015f11d57592f015f1aad7592fbe5f1aad7592fbe5f11d57592f015f71d575cca015f7aad75ccabe5f7aad75cca015f700003cca000af000758ae7df2f000758aebe5f700003ccabe5f71d575cca
noncomputable def c2193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2215720660940974) c2193trl c2193trr
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24342345149) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0x1d575aad7500075aaeab5aeab00eab5d56b0000300000), (unpackWindows 10 4 5 0xcbef92bef9be5f7015f77df2f000af7df29000a90000500000), c2193t⟩
theorem c2193tll_closed : every (GhostNGram.checkLocal c2193M c2193S 3) c2193tll.values = true := by
  decide +kernel
theorem c2193tlr_closed : every (GhostNGram.checkLocal c2193M c2193S 3) c2193tlr.values = true := by
  decide +kernel
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 3) c2193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3587677942626260) c2193tll c2193tlr (by decide +kernel) c2193tll_closed c2193tlr_closed
theorem c2193trl_closed : every (GhostNGram.checkLocal c2193M c2193S 3) c2193trl.values = true := by
  decide +kernel
theorem c2193trr_closed : every (GhostNGram.checkLocal c2193M c2193S 3) c2193trr.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 3) c2193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2215720660940974) c2193trl c2193trr (by decide +kernel) c2193trl_closed c2193trr_closed
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 3) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24342345149) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 9006700677
noncomputable def c2194tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c0f0f3fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c2194tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f4ff3d0c3f4f0fd3c0f4fc3d0fff000f103fc4f33d
noncomputable def c2194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c2194tll c2194tlr
noncomputable def c2194trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff323c3f8f0323f0c8f33203ff43ffd00ff433fd3cff4fffd
noncomputable def c2194trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3ff0cfff33ff3cfff03ff30f3cff8fffefc03fff0f
noncomputable def c2194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64766) c2194trl c2194trr
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2194t⟩
theorem c2194tll_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tll.values = true := by
  decide +kernel
theorem c2194tlr_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tlr.values = true := by
  decide +kernel
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c2194tll c2194tlr (by decide +kernel) c2194tll_closed c2194tlr_closed
theorem c2194trl_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194trl.values = true := by
  decide +kernel
theorem c2194trr_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194trr.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64766) c2194trl c2194trr (by decide +kernel) c2194trl_closed c2194trr_closed
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 14126700677
noncomputable def c2195tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca04002e6eb7b47c663aadf91f19e6eb7e4000a0001231f19800048c00000000600a9380001809a4e00006000028eab7b4
noncomputable def c2195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f19af375bd000a01d5695f1980755a5000abcdd6f40548003a9d000175b4a040000eab69500019bada563348003a9d
noncomputable def c2195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89576065) c2195tll c2195tlr
noncomputable def c2195trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x233480003822be39baf3366f8e6ebccd01520000e08af88eabccd8cdf55e6f14057dd79bc58cdf75e6f166f88eabccd
noncomputable def c2195trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26f8dd799df2be355e677e6f8d5799df2be375e677caf880039d78cde01d62b8057af378ae8cdebcde2ba6f880039d7
noncomputable def c2195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23488583854) c2195trl c2195trr
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23577729989) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbaf355e579b8075cdd63aac0018000), (unpackWindows 9 3 5 0x3e339be257c633780af8cd202a40028000), c2195t⟩
theorem c2195tll_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tll.values = true := by
  decide +kernel
theorem c2195tlr_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tlr.values = true := by
  decide +kernel
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89576065) c2195tll c2195tlr (by decide +kernel) c2195tll_closed c2195tlr_closed
theorem c2195trl_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195trl.values = true := by
  decide +kernel
theorem c2195trr_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195trr.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23488583854) c2195trl c2195trr (by decide +kernel) c2195trl_closed c2195trr_closed
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23577729989) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 15406700677
noncomputable def c2196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fd3cff4f0fd03fc7f03dfc3f43ffcfc0c4303c000c3f0300cff000f1
noncomputable def c2196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfffffff3fffbf03ffc3fcf0323c3f8fffd03ff43ffdffff4f3fe
noncomputable def c2196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c2196tl c2196tr
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2196t⟩
theorem c2196tl_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tl.values = true := by
  decide +kernel
theorem c2196tr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tr.values = true := by
  decide +kernel
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c2196tl c2196tr (by decide +kernel) c2196tl_closed c2196tr_closed
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 21806700677
noncomputable def c2197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff40ff13c3f433fd0cff03ffc000c3f0300c0f000f1
noncomputable def c2197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffff03ffc3fff3ff3c3f8f3fe0fff4fffd3c0c8fffe
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2197t⟩
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tl.values = true := by
  decide +kernel
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tr.values = true := by
  decide +kernel
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 23086700677
noncomputable def c2198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fd003c40ff13c3f433fc000c3f0300c0f03ffc
noncomputable def c2198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffff0fffcffcfffe3c0c8f0fe3cffbf03f
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2198t⟩
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tl.values = true := by
  decide +kernel
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tr.values = true := by
  decide +kernel
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 1294708677
noncomputable def c2199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33ffce033f3cef0c83ce3f3bcfdc3c4cfd30f0030f0c003c03c4c32
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2199t⟩
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  decide +kernel
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 2574708677
noncomputable def c2200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f403d33f40f100c3c3030f30f1
noncomputable def c2200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ffce033f3ce03cb0f20f38fce
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2200t⟩
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tl.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tr.values = true := by
  decide +kernel
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 8974708677
noncomputable def c2201tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc3f3f00ffc0fff0fc3c033f0000c3f0303c3c0f3f0
noncomputable def c2201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f43f313fcc400f10ccc4f3310cff03ffc3c0c40f31
noncomputable def c2201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c2201tll c2201tlr
noncomputable def c2201trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f38f0ce0cf38f3ce3fff4f0323cff40ffd0fff40ff2
noncomputable def c2201trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f3fc3cf03f3ccfcff033c03cf3ff3bc00f3033cc3cf
noncomputable def c2201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c2201trl c2201trr
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2201t⟩
theorem c2201tll_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tll.values = true := by
  decide +kernel
theorem c2201tlr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tlr.values = true := by
  decide +kernel
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c2201tll c2201tlr (by decide +kernel) c2201tll_closed c2201tlr_closed
theorem c2201trl_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201trl.values = true := by
  decide +kernel
theorem c2201trr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201trr.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c2201trl c2201trr (by decide +kernel) c2201trl_closed c2201trr_closed
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 10254708677
noncomputable def c2202tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc3f3f00ffc0fff0fc3c033f0000c3f0303c3c0f3f0
noncomputable def c2202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c80ffd0fff4fffd3c3f433fd0cff03ffc003c4f3fd
noncomputable def c2202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c2202tll c2202tlr
noncomputable def c2202trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3833ce3cf380fce3fcc80ff23ccc80f320fcc8f0ce
noncomputable def c2202trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfcff0f3c0fcf33f3c03cff003cc0cff033cc3cf
noncomputable def c2202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c2202trl c2202trr
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2202t⟩
theorem c2202tll_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tll.values = true := by
  decide +kernel
theorem c2202tlr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tlr.values = true := by
  decide +kernel
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c2202tll c2202tlr (by decide +kernel) c2202tll_closed c2202tlr_closed
theorem c2202trl_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202trl.values = true := by
  decide +kernel
theorem c2202trr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202trr.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c2202trl c2202trr (by decide +kernel) c2202trl_closed c2202trr_closed
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 14094708677
noncomputable def c2203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f383cecf3bfcef3f70f133f4c3c00c3c3003c7c32
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2203t⟩
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  decide +kernel
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 15374708677
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc3c4c3d33f4c3100c3c3030f00f1
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffff3803f03ff3ce033b0ce0f38fce
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 20494708677
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffd3c3f433fd003c433fc0fff00ff13ffc0f3f003fc0f0f0000c3f0300cfc0303c
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fffcfff00ffcc0fff03ffc3ff3ff38f3ce03f38f0ce3c0c80ff20cf3bc03f
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 1310708677
noncomputable def c2206tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03c3c3f0c3f0f0fc0303c303c3c0f0000c3c030fc0c003f0
noncomputable def c2206tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc433f13cfc7f3f1003c4f0f10cff0f3fcfcff3f0f1
noncomputable def c2206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c2206tll c2206tlr
noncomputable def c2206trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3bf00e3c33bf0cefc3f4f0323ffc7fff13c3f7f032
noncomputable def c2206trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3c0f0f0fc3cff0f0cc3cf30ffcf38f00ffc03ff30f
noncomputable def c2206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c2206trl c2206trr
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2206t⟩
theorem c2206tll_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tll.values = true := by
  decide +kernel
theorem c2206tlr_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tlr.values = true := by
  decide +kernel
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c2206tll c2206tlr (by decide +kernel) c2206tll_closed c2206tlr_closed
theorem c2206trl_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206trl.values = true := by
  decide +kernel
theorem c2206trr_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206trr.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c2206trl c2206trr (by decide +kernel) c2206trl_closed c2206trr_closed
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 2590708677
noncomputable def c2207tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c4f0fcfc3f0c0310c0f030fc000c33030fc0c330fc
noncomputable def c2207tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cbc0fd3c3f7f0fd30fc7c3f1c03c403f1c0fc4c0fd
noncomputable def c2207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2207tll c2207tlr
noncomputable def c2207trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f33ce3cf3bf3ce3c03bf00eccfc8f3f2fcfc833ce
noncomputable def c2207trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3c3f0fcfc3cff0fc3c3ccf0f3c03ff00f03c3fcf0f
noncomputable def c2207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c2207trl c2207trr
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2207t⟩
theorem c2207tll_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207tll.values = true := by
  decide +kernel
theorem c2207tlr_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207tlr.values = true := by
  decide +kernel
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2207tll c2207tlr (by decide +kernel) c2207tll_closed c2207tlr_closed
theorem c2207trl_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207trl.values = true := by
  decide +kernel
theorem c2207trr_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207trr.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c2207trl c2207trr (by decide +kernel) c2207trl_closed c2207trr_closed
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 3870708677
noncomputable def c2208tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c4f0fcfc3f000f10c0f030fc000c33030fc0c330fc
noncomputable def c2208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc803f2c0fc8c3f2300cbc032f03f4f0fdfc3f4f032
noncomputable def c2208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2208tll c2208tlr
noncomputable def c2208trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f33ce3cf3bf3ce3c03bf00eccfc8f3f2fcfc833ce
noncomputable def c2208trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3c3f0fcfc3cff0fc3c3ccf0f3c03ff00f03c3fcf0f
noncomputable def c2208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c2208trl c2208trr
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2208t⟩
theorem c2208tll_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tll.values = true := by
  decide +kernel
theorem c2208tlr_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tlr.values = true := by
  decide +kernel
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2208tll c2208tlr (by decide +kernel) c2208tll_closed c2208tlr_closed
theorem c2208trl_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208trl.values = true := by
  decide +kernel
theorem c2208trr_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208trr.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c2208trl c2208trr (by decide +kernel) c2208trl_closed c2208trr_closed
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 7710708677
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cfcfc3fff00c0f3fc30000c3f030030c3ff30
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3fcc833ce0ff38f0323c3f4fcfd3fff4fc32
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 8990708677
noncomputable def c2210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fd003c4003d0f3f03c3c0c3f00c31fffc3ff30fcfc3fc30000c3f0300fcc0303c
noncomputable def c2210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f0c03c3c0f0cf38fc0e3fc383fce00fc8ff32003c8f0323f3f4fffd3f0c8f00e
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2210t⟩
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tl.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tr.values = true := by
  decide +kernel
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 15390708677
noncomputable def c2211tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f13c3f400f10cfc4f3f13c3f3f0fc000c3f0300c0f3f031
noncomputable def c2211tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfff03f03cfc3f3f3cf3bf3ce3c0cbf00e0cf38f03f
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2211t⟩
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tl.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tr.values = true := by
  decide +kernel
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 16670708677
noncomputable def c2212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0320cfc8f0fdfc3f4f0323c3f3f0fc000c3f0300c0f000f1
noncomputable def c2212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfff03f03cfc3f3f3cf3bf3cefcfcbf00e0cf38f03f
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2212t⟩
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tl.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tr.values = true := by
  decide +kernel
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 20510708677
noncomputable def c2213tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3f400f100fc430fc0f0f000fc0f3f3fff0033c3f3f0ffcc00030fc0c3fc30003c0303c
noncomputable def c2213tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f0c0fc3c3f0ff38ff0e0cf38003f0f038300e3c038fc323fff4f0323fcc8fc0e
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2213t⟩
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tl.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tr.values = true := by
  decide +kernel
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 21790708677
noncomputable def c2214tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1520000e0805cab4fadd0173ad3eb740548003a9d0000000ca0400055912810172053eb74b9bab4f9d42e6e000e750b9b814f9d4000a3ab331000000001802a4e0000600002800048c000afab3310b9beb4f9d4
noncomputable def c2214tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2e6fad69f3cb9b815a7cf2e6ead69f3c0003eac897000ba7d59980000eac8972e6e0029f3f379eb5ad3ecde6056b4fb379ab5ad3e0173a7d6ec80028075626017201d6ec805ca9f5bb2cde6002b4f8002a9f5666
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3537308222734) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x35ad2b5a02b5a7d54fa8075d69ead3c0a7beac1d5800280018000), (unpackWindows 5 3 5 0xb92e6e02a40028000), c2214t⟩
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214tl.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214tr.values = true := by
  decide +kernel
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3537308222734) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 1326708677
noncomputable def c2215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fffe333f3fef0c83fe3ffbcfdc3c4cfd30f0030f0c303c03c4c32
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2215t⟩
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  decide +kernel
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 2606708677
noncomputable def c2216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fffe333c3fe33cbcf23ffbcfdc0f4cfdf0f0030f0c0c3c03c7c32
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2216t⟩
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  decide +kernel
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 7726708677
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3cf3f3c03c7c3c00c3c3030f033c
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fffe333c3fef0c8cf2f3c8ffe
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 9006708677
noncomputable def c2218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3f4333d0fcf400f10c0f03c3c030f7f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc3fff0
noncomputable def c2218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3c3f0f0fff8330f3c33c0cfe3fcc800f23f0c8f3fd3fff4f0323ccc833fe
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2218t⟩
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tl.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tr.values = true := by
  decide +kernel
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 14126708677
noncomputable def c2219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffef0c83fefff80f133f4c3c00c3c30f0f3cfd
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2219t⟩
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  decide +kernel
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 15406708677
noncomputable def c2220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c3030f00f1
noncomputable def c2220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcffe33fbcfe0ffbffe
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2220t⟩
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tl.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tr.values = true := by
  decide +kernel
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 21806708677
noncomputable def c2221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c80ff20fff4f3fd03ff4fffd3c3f43ffc003c4303c000c3f0300cff033fd
noncomputable def c2221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fffffffffcffc33ff3cffc3fff3c3fcfffefc0fc0ffe0cff8f3fe0fffbf0ff
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2221t⟩
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tl.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tr.values = true := by
  decide +kernel
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 23086708677
noncomputable def c2222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefff8cfdf3f4c3c00c3c3003c7c32
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2222t⟩
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  decide +kernel
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 2622708677
noncomputable def c2223tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1f00f433fc3cff3f3fcfc0f0f0fc000c3f0300c0f3f0fc
noncomputable def c2223tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c8f032fc0c8f0f200ff4c3fdf03f4f0fdfc3f7c3fd
noncomputable def c2223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2223tll c2223tlr
noncomputable def c2223trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffbf03e3c3fbf0fe0ffc8fff23cfcbf3f203fcbfff2
noncomputable def c2223trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c0fcf0ff3cffcf0cf3cf3cffcff8f0cffc33ff3cf
noncomputable def c2223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c2223trl c2223trr
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2223t⟩
theorem c2223tll_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223tll.values = true := by
  decide +kernel
theorem c2223tlr_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223tlr.values = true := by
  decide +kernel
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2223tll c2223tlr (by decide +kernel) c2223tll_closed c2223tlr_closed
theorem c2223trl_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223trl.values = true := by
  decide +kernel
theorem c2223trr_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223trr.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c2223trl c2223trr (by decide +kernel) c2223trl_closed c2223trr_closed
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 7742708677
noncomputable def c2224tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3c3fcf0f33cfccf00f3c0c0f3f03c000c3f03003cc0333c
noncomputable def c2224tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fd3c0c800f1033c4f0fdfcff0fffc3c3f3f0fc3cff3fffc
noncomputable def c2224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261948) c2224tll c2224tlr
noncomputable def c2224trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fe0cff8fff2fffcbf03e3cfcbf3f23c3cbf0f20cfc83ff2
noncomputable def c2224trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c0fcf0ff3cffcffc33cf3cffcffbfffe3c33ff3cf
noncomputable def c2224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c2224trl c2224trr
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2224t⟩
theorem c2224tll_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224tll.values = true := by
  decide +kernel
theorem c2224tlr_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224tlr.values = true := by
  decide +kernel
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261948) c2224tll c2224tlr (by decide +kernel) c2224tll_closed c2224tlr_closed
theorem c2224trl_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224trl.values = true := by
  decide +kernel
theorem c2224trr_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224trr.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c2224trl c2224trr (by decide +kernel) c2224trl_closed c2224trr_closed
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 9022708677
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x52400035c7400005cd6050100001735f445400000000c5010001435cd7d80000539735f600000173521404000539735f480001d735f551000050d735f481d58435cd6cb00000000003001491c00000c0000050000090c1d584e5cd6cb0000734b3955c
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1d584e5dd39bc00075cd2ce571d58435dd39bc00000d7352170075435cd2df801d539734b7e00000e5cd607c01d55cd2e13a5616c00d774d9585b74e5dd3600000b3971c0801d55dd397850052400001c08000035f447020001400d73498000774e5cd56
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 884184861) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x5cd7ce5dd0d775d3970035d774e34b38e5cd0d735734b0000c0000), (unpackWindows 6 3 6 0x1d58401d5005240007000140000), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 884184861) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 14142708677
noncomputable def c2226tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cbf0323c3f7f3fc003c7f0fd0cff0f0fcfc3f0303c000c3f030fc0f0f3fc
noncomputable def c2226tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fffcffc3ffffc3fff3fe3c3fc33fe3c3fbf0fe3cff833ff
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2226t⟩
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tl.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tr.values = true := by
  decide +kernel
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 16702708677
noncomputable def c2227t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffcf0320cff800f1000c3f0300c0f0f0fd
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2227t⟩
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227t.values = true := by
  decide +kernel
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 20542708677
noncomputable def c2228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff103ff03ffc003c4303c000c3f03003fc033fc
noncomputable def c2228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff3fff833ff03ffcf3fe3c0c8f0fe0cff83ffe
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2228t⟩
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228tl.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228tr.values = true := by
  decide +kernel
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 21822708677
noncomputable def c2229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd003c40ff13c3f433fc000c3f0300c0f03ffc
noncomputable def c2229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc33ff03ffcf3fe03fc8f0fe0cff8fffe
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2229t⟩
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tl.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tr.values = true := by
  decide +kernel
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
