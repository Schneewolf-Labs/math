import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c45M : Machine 4 := unpackMachine4 14085307297
noncomputable def c45tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x115b00038e03cd4000d111f35000344401ec000e3811a5000018000000000600f350000180acd400006014868000180
noncomputable def c45tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe31c599a90000f4d40038071c59522a01c71651598003c29522c01c6380000000320101e6000f0a548d0003c29
noncomputable def c45tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953255136) c45tll c45tlr
noncomputable def c45trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f3546387a2000e000e6480000e38b1e3cd518e1e89159800050e00000190e08000463838201e6000143948d000050e
noncomputable def c45trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a4000068f000e38c678a6a78e319e29a9001e2baa6a40e38b5653e601c55180038078b4e522a01e2d3948a80039e2
noncomputable def c45tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32615372102) c45trl c45trr
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655378414681) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xa46948aa2b353e603ce6a7be6a3cd535200038000), c45t⟩
theorem c45tll_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tll.values = true := by
  decide +kernel
theorem c45tlr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tlr.values = true := by
  decide +kernel
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953255136) c45tll c45tlr (by decide +kernel) c45tll_closed c45tlr_closed
theorem c45trl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trl.values = true := by
  decide +kernel
theorem c45trr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trr.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32615372102) c45trl c45trr (by decide +kernel) c45trl_closed c45trr_closed
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655378414681) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 14085315297
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x45ac000ecd6d6b0003b358a90000ecd4000000320101e2000e8a548b0003b3501e4000df42d6680001803c54000d0f1486800018000000000600f150000180459a0000600009006f7d0
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x116b000068fb5ac0001a3e2a4000068f000e01d25180038def8d2522c0001a3c0038003892000037d24780003df4382000037be924000006438201e20001438078806f53e
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939981385) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 8 3 5 0xb5ac8b5948b00f13c5515200038000), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939981385) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 14085331297
noncomputable def c47tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7b00038e001ec3d3e380f3500034443cd43d3d110f35574f4443cd401e9e80f350eba7a000000000600f350000180521a0000600f3556ba7a0
noncomputable def c47tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79d74fc299a90000f4d4000000320101e6000f0a40798f4fc29521a01d6ba14868eb5ae8002c01c638000b69f18e0521a000eba1486d6b5ae8
noncomputable def c47tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33109113056) c47tll c47tlr
noncomputable def c47trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003992000038e2c780000064382000118e0e08079800050e000fa7c71640000e31c599a903ad74d66a456b5d35000e01c71640003e31c59
noncomputable def c47trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a915ae9afe6a4000068f9a9001e9afe6a40eba6bf000fa7e2d380038e319e201e601c5518079e9f1546000e01e2d38003be319e2
noncomputable def c47tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65243934) c47trl c47trr
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655364013365) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2b5d0eba00f55ad475a80757c6238c74f88071ae9e3d3c0018000), (unpackWindows 5 3 5 0xf33cd535200038000), c47t⟩
theorem c47tll_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tll.values = true := by
  decide +kernel
theorem c47tlr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tlr.values = true := by
  decide +kernel
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33109113056) c47tll c47tlr (by decide +kernel) c47tll_closed c47tlr_closed
theorem c47trl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47trl.values = true := by
  decide +kernel
theorem c47trr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47trr.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65243934) c47trl c47trr (by decide +kernel) c47trl_closed c47trr_closed
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655364013365) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 14085347297
noncomputable def c48tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9aac01c638007b00038e053ec000e38000b00718e0521a0000600f35000344400000000600f3500001807d5400006037350003444
noncomputable def c48tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x64382000038c7164f350e31c59dcd438c71640038071c5901e6000f0a54fa8003c299a90000f8d66a78071c59
noncomputable def c48tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c48tll c48tlr
noncomputable def c48trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf350e38b3edcd401f1e88079c638daa9ee718e36a80000e38b1e01e600014394fa800050e000e000e648f35007c7a2
noncomputable def c48trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a4000068f3cf638c678b73d8e319e29a9e000ebca6a78078b5601e601c551a7b98071546000e01e2d380038e319e2
noncomputable def c48tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3793813211966) c48trl c48trr
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73630594) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0x1b9ecf3da9f59ee603ce6a7ee6a3cd535200038000), c48t⟩
theorem c48tll_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tll.values = true := by
  decide +kernel
theorem c48tlr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tlr.values = true := by
  decide +kernel
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c48tll c48tlr (by decide +kernel) c48tll_closed c48tlr_closed
theorem c48trl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48trl.values = true := by
  decide +kernel
theorem c48trr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48trr.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3793813211966) c48trl c48trr (by decide +kernel) c48trl_closed c48trr_closed
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73630594) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 14085395297
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x45ee000eed6f7b8003bb58a90000eed4000000320101e2000e8a548b8003bb501e4000df42f7680001803c54000d0f1486800018000000000600f15000018045da0000600009006f7d0
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x117b800068fbdee0001a3e2a4000068f000e01d25180038def8d2522e0001a3c0038003892000037d24780003df4382000037be924000006438201e20001438078806f53e
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939981385) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 8 3 5 0xbdee8bdd48b80f13c5515200038000), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939981385) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 14085411297
noncomputable def c50tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7b0f6f8e06d1bb7edf4007b00038e06d1a01edf40f353f6f444521a01edf41486edfb7d03cd4000d110f35007b7a03cd5b7ede81486800018000000000600f3500001806d1a0000600f350f6f444
noncomputable def c50tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28da0003db59a90000f6d50da0003db501e63dbf0a4000000320101e6000f0a4079bf6fc29521afdbe9b14868f6fa6c6d1a3dbe9b14868003a6c002c01c638000b6df18e06d1a000e9b1b46bf6fa6c
noncomputable def c50tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33084078304) c50tll c50tlr
noncomputable def c50trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3e38b1e000e000e6480000e38b1e000118e0e080003e31c5900000190e08079800050e000fb7c71668da3f6fdb5000e01c71666a43f6fdb543683dbf6d68da0f6fdb54368fdbf6d40000e31c59
noncomputable def c50trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4369b7edafe8da6dfb6bfa36801edafe6a4007b6bf436801edafe6a46dfb6bf43680001a3c003be319e29a900001a3c003edf8b4e01e7b7c55180038078b4e000e38c678a8da000068f
noncomputable def c50tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32615372102) c50trl c50trr
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655379717557) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x36fd807b7c6238c76f880717ede3dbc0018000), (unpackWindows 9 3 5 0x51b4436803cdb46a90d3cd535200038000), c50t⟩
theorem c50tll_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tll.values = true := by
  decide +kernel
theorem c50tlr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tlr.values = true := by
  decide +kernel
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33084078304) c50tll c50tlr (by decide +kernel) c50tll_closed c50tlr_closed
theorem c50trl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50trl.values = true := by
  decide +kernel
theorem c50trr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50trr.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32615372102) c50trl c50trr (by decide +kernel) c50trl_closed c50trr_closed
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655379717557) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 15365283297
noncomputable def c51tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9aa801c636007a00038d853e8000e36000a00718d852340002240f35000344400000000600f3500001807cd400006033350003444
noncomputable def c51tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x190e08f350e31b51ccd438c6d466a40011b69000e01c6d466a78071b510000000c8040798003b2953e6000eca40000e31b51
noncomputable def c51tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1410494104065) c51tll c51tlr
noncomputable def c51trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xccd438da8fa799c636caa9a9000134d8f350e36a3e3cd408d9e8b33502367a201e600014380038003992000038da878079c636caa
noncomputable def c51trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a4000068f000e38c6768f3c8e319daccf238c676a6a78076a4e01e601c551a7998071546000e01da93a6a780119da
noncomputable def c51tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1441364182342) c51trl c51trr
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73622402) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3100e200440018000), (unpackWindows 11 3 5 0x199e4f3ccf3353e603ce6a7e66a3cd535200038000), c51t⟩
theorem c51tll_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tll.values = true := by
  decide +kernel
theorem c51tlr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlr.values = true := by
  decide +kernel
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1410494104065) c51tll c51tlr (by decide +kernel) c51tll_closed c51tlr_closed
theorem c51trl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trl.values = true := by
  decide +kernel
theorem c51trr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trr.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1441364182342) c51trl c51trr (by decide +kernel) c51trl_closed c51trr_closed
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73622402) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 16645283297
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe73800038269ce0000e080788003a29000e01be9240000defa4901e4000df40009006f7d000000000600f1500001803c54000d0f00000003201
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a900001a3c078806f53e000e01d25180038def8d201e200014380038003892521a0000e0800000643820000f7d0e080000df491e
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1156285727618) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 9 3 5 0xf1521a78aa2a421a769ce739c0038000), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1156285727618) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 18053283297
noncomputable def c53tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0040c1c3333cc00043f0cfc00f000c3030c3c300c
noncomputable def c53tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332c0c8c32f0c8fc1ff043c13307cc1cf04032
noncomputable def c53tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c53tll c53tlr
noncomputable def c53trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33bfcecc38f0efc3bff2f03bcf2fcc8cf23fc830e
noncomputable def c53trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f300fc0300fc0ff
noncomputable def c53tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c53trl c53trr
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c53t⟩
theorem c53tll_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tll.values = true := by
  decide +kernel
theorem c53tlr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tlr.values = true := by
  decide +kernel
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c53tll c53tlr (by decide +kernel) c53tll_closed c53tlr_closed
theorem c53trl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trl.values = true := by
  decide +kernel
theorem c53trr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trr.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c53trl c53trr (by decide +kernel) c53trl_closed c53trr_closed
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 18693283297
noncomputable def c54tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0040c1c3333cc30043f0cfc00f000c3030c3c300c
noncomputable def c54tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32cf04fc13307cc10f07fc1
noncomputable def c54tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c54tll c54tlr
noncomputable def c54trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33bfcecc38f0efc38c0ef03800e3fcbff2c03830e
noncomputable def c54trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f30cfc3300fc0ff
noncomputable def c54tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c54trl c54trr
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c54t⟩
theorem c54tll_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tll.values = true := by
  decide +kernel
theorem c54tlr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tlr.values = true := by
  decide +kernel
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c54tll c54tlr (by decide +kernel) c54tll_closed c54tlr_closed
theorem c54trl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54trl.values = true := by
  decide +kernel
theorem c54trr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54trr.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c54trl c54trr (by decide +kernel) c54trl_closed c54trr_closed
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 18949283297
noncomputable def c55tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3333cc03330cc33303f0cfc00f000c3030c3c300c
noncomputable def c55tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbfc10ccb3320f073c1c304cc1f304fc1
noncomputable def c55tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c55tll c55tlr
noncomputable def c55trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce00ccf0efc3bccef03830ef3c8ff2ffcb30e
noncomputable def c55trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ff0cc03fc0fc0ff
noncomputable def c55tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c55trl c55trr
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c55t⟩
theorem c55tll_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tll.values = true := by
  decide +kernel
theorem c55tlr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tlr.values = true := by
  decide +kernel
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c55tll c55tlr (by decide +kernel) c55tll_closed c55tlr_closed
theorem c55trl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55trl.values = true := by
  decide +kernel
theorem c55trr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55trr.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c55trl c55trr (by decide +kernel) c55trl_closed c55trr_closed
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 20485283297
noncomputable def c56tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7a00038d83cd4000d110f3501af4443cd4d6bd110f3501ad7a000000000600f3500001803cd40035e80f3535ad7a0
noncomputable def c56tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01c6d4407981afb2901e6d6beca4000000320101e8d6be36000a00718d80028d7c63600798003b29
noncomputable def c56tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32750893272) c56tll c56tlr
noncomputable def c56trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x798071546000e000e6480000e36a1e0000f8da8780004636382000038c6d440003e31b5100000190e08079800050e
noncomputable def c56trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a90d6b5afe6a4000d6bf9a9006b5afc003be319da000e01da938003b5f6a4e000e38c676a6a4000068f
noncomputable def c56tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32671470918) c56trl c56trr
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996088657) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf8c4718b5f100e2d6bc0d7b5ad035a00340018000), (unpackWindows 4 3 5 0x1e679a80038000), c56t⟩
theorem c56tll_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tll.values = true := by
  decide +kernel
theorem c56tlr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tlr.values = true := by
  decide +kernel
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32750893272) c56tll c56tlr (by decide +kernel) c56tll_closed c56tlr_closed
theorem c56trl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56trl.values = true := by
  decide +kernel
theorem c56trr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56trr.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32671470918) c56trl c56trr (by decide +kernel) c56trl_closed c56trr_closed
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996088657) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 21765283297
noncomputable def c57tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x8ee01a366a03f201a366a096d0003466800381994a708f080035c8c0e5000332403ee80034064000000006001a2000006008e48000060082d00034668
noncomputable def c57tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x399ad9b108f091b39d4c96d29b3a6c00e991b35ad80e9a9b35ad882d11b3a6c096d11b3a6c03f219d366a03ee91b39cb43eea9b39cb482d29b3a6c0
noncomputable def c57tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9818728523424) c57tlll c57tllr
noncomputable def c57tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x8f0800ba0b93f041a350d1001c19938513ee800b5481001d9ad889900016cd2c39831c0033449000000308010e3400320210000ca52c39971c0033449
noncomputable def c57tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x8f091bd7d393eea9bd7d390e7d1b36d210e7e9b36d213ee91bd7d39971d1b360e1831e9b360e13f059d350d18f2d9d350d1831d1b360e1971e9b360e1
noncomputable def c57tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9838723813585) c57tlrl c57tlrr
noncomputable def c57tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9829732293964) c57tll c57tlr
noncomputable def c57trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x1c1902836001cca53e5a00016c41c1e831c000242e971c000242e0e34000100e001c0031a1200001840e0200012960e0200026960e020000c9c1c1e
noncomputable def c57trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x3f051bd8efa8f2d1bd8efa971c1a384f6831d9d384f6971d9d384f60e7c5aa82ea0e7debe82ea001d9b64c7e0e7c19974963f0400b8eaa831c1a384f6
noncomputable def c57trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7898742362) c57trll c57trlr
noncomputable def c57trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x3f059b0691e8f2d9b0691e971c5d0970a3f0419a691e8f2c19a691e831debe970a971debe970a8f2e9bd8efa0e7d1a891060e7e9a89106831c5d0970a
noncomputable def c57trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x75399d37acf85399d37acf84b8000160f75381a37acf85381a37acf0e7d9ad75368f2c00b8f42971d1a8712e831e9a8712e971e9a8712e7480000160f
noncomputable def c57trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9010063896878) c57trrl c57trrr
noncomputable def c57tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4331101064954) c57trl c57trr
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9829732941113) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 7 0x19d35b369bd46f69b346cd9ad32941a3066400b000c000), (unpackWindows 10 2 7 0x8f2e5c7831e3c23f04fba0e7c38d001c000), c57t⟩
theorem c57tlll_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tlll.values = true := by
  decide +kernel
theorem c57tllr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tllr.values = true := by
  decide +kernel
theorem c57tll_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9818728523424) c57tlll c57tllr (by decide +kernel) c57tlll_closed c57tllr_closed
theorem c57tlrl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tlrl.values = true := by
  decide +kernel
theorem c57tlrr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tlrr.values = true := by
  decide +kernel
theorem c57tlr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9838723813585) c57tlrl c57tlrr (by decide +kernel) c57tlrl_closed c57tlrr_closed
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9829732293964) c57tll c57tlr (by decide +kernel) c57tll_closed c57tlr_closed
theorem c57trll_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trll.values = true := by
  decide +kernel
theorem c57trlr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trlr.values = true := by
  decide +kernel
theorem c57trl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7898742362) c57trll c57trlr (by decide +kernel) c57trll_closed c57trlr_closed
theorem c57trrl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trrl.values = true := by
  decide +kernel
theorem c57trrr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trrr.values = true := by
  decide +kernel
theorem c57trr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9010063896878) c57trrl c57trrr (by decide +kernel) c57trrl_closed c57trrr_closed
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4331101064954) c57trl c57trr (by decide +kernel) c57trl_closed c57trr_closed
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9829732941113) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 23173283297
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c1c3333cc00043f0cfc00f000c3030c3c300c
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb03230cbc323f07fc1f3043c1cf04032
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03b3f23fcbff233cbcf2fcc80f2c3c83f2
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffffce000c03f333bccecc38f0efc38fce
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 23429283297
noncomputable def c59tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30700cc3333ccc3c03f000c303003c33f0
noncomputable def c59tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32cf04fc13307cc10f07fc1
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c59tll c59tlr
noncomputable def c59trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3bff2303bc0e0fcb3f2c3c8cf2f3c8ff2
noncomputable def c59trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc00300fc0fff338fce3c3bf0e333bfce
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c59t⟩
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tll.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tlr.values = true := by
  decide +kernel
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59trl.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59trr.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 23813283297
noncomputable def c60tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc01030700cc3333ccc3c03f000c303003c33f0
noncomputable def c60tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3203c8332ccc8f32cf04fc13307cc10f07fc1
noncomputable def c60tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c60tll c60tlr
noncomputable def c60trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0c3800ec038c0ecfc8ff233cbcf20fcbff2
noncomputable def c60trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03300fc0fff338fce3c3bf0e333bfce
noncomputable def c60tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c60trl c60trr
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c60t⟩
theorem c60tll_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tll.values = true := by
  decide +kernel
theorem c60tlr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tlr.values = true := by
  decide +kernel
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c60tll c60tlr (by decide +kernel) c60tll_closed c60tlr_closed
theorem c60trl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60trl.values = true := by
  decide +kernel
theorem c60trr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60trr.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c60trl c60trr (by decide +kernel) c60trl_closed c60trr_closed
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 24069283297
noncomputable def c61tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30700cc3333ccc3c03f000c303003c33f0
noncomputable def c61tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32cf04fc13307cc10f07fc1
noncomputable def c61tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c61tll c61tlr
noncomputable def c61trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3bff2303bc0e0fcb3f2c3c8cf2f3c8ff2
noncomputable def c61trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03300fc0fff338fce3c3bf0e333bfce
noncomputable def c61tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c61trl c61trr
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c61t⟩
theorem c61tll_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tll.values = true := by
  decide +kernel
theorem c61tlr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tlr.values = true := by
  decide +kernel
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c61tll c61tlr (by decide +kernel) c61tll_closed c61tlr_closed
theorem c61trl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61trl.values = true := by
  decide +kernel
theorem c61trr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61trr.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c61trl c61trr (by decide +kernel) c61trl_closed c61trr_closed
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 24773283297
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x7001c33300ccc333cc0fc00f0c3c033000c3030ccc33f0
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c32ff073c13f04032f3070c13307f01cc04f0103043c1
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c62tll c62tlr
noncomputable def c62trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3b30e303800ec03bc0e3fc8cf2f3c8f320ccb332fccbff2
noncomputable def c62trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc03f0f0f3c30cfc303030ffcefc3bcce000f0c3
noncomputable def c62tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c62trl c62trr
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62trl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trl.values = true := by
  decide +kernel
theorem c62trr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trr.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c62trl c62trr (by decide +kernel) c62trl_closed c62trr_closed
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 25413283297
noncomputable def c63tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30700cc3333ccc3c03f000c303003c33f0
noncomputable def c63tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32ff04332cccb3c13307cc10f04fc1
noncomputable def c63tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c63tll c63tlr
noncomputable def c63trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e0c3b30e3c3bff233cbcf23fcbc0e
noncomputable def c63trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcfcc03f03ff0f3ff3803303cc3f3
noncomputable def c63tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c63trl c63trr
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c63t⟩
theorem c63tll_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tll.values = true := by
  decide +kernel
theorem c63tlr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tlr.values = true := by
  decide +kernel
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c63tll c63tlr (by decide +kernel) c63tll_closed c63tlr_closed
theorem c63trl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63trl.values = true := by
  decide +kernel
theorem c63trr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63trr.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c63trl c63trr (by decide +kernel) c63trl_closed c63trr_closed
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 2565315337
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300ccc303f003c30f0cfc33303cc0c3000c3030f0c3f30
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff040cd0f073c13f070c13304301cf300010307cc1
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c64tll c64tlr
noncomputable def c64trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2ccc8f32fcc8c32f0c80323337ccdc0c8332
noncomputable def c64trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30fff3800fc03cf0efc3830effcbc0ecc3bcce
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trl.values = true := by
  decide +kernel
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trr.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 15365315337
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f0fcc00f0c3c0330ccc0c3000c3030f0c0f30
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc13307cc10f04f0103073cccc330cc30070c1
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2fcc8cf2f3c8332ccc8ccd03370cdf334f32
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33fff3803fc0fcf0efc3830ec03bc0ecc3bcce
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 1285355337
noncomputable def c66tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c0ccf0303c0ff30003c3c0f03ccc0fc30f0cc0f030000c3c030f30c3cf30
noncomputable def c66tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f33cfccf0333c30cf3c33ccccf0030cff0f3fc3c3f000fc0c3f003fc3cc0c
noncomputable def c66tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c66tll c66tlr
noncomputable def c66trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c83cf200cc830cd0f3340f320ff04f3c103f0403c13c304fcc10cf04ffc1
noncomputable def c66trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00c3cfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c66tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c66trl c66trr
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c66t⟩
theorem c66tll_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tll.values = true := by
  decide +kernel
theorem c66tlr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tlr.values = true := by
  decide +kernel
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c66tll c66tlr (by decide +kernel) c66tll_closed c66tlr_closed
theorem c66trl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trl.values = true := by
  decide +kernel
theorem c66trr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trr.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c66trl c66trr (by decide +kernel) c66trl_closed c66trr_closed
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 2) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 2565355337
noncomputable def c67tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33c003f0f03c0ff30303c0ccf03ccc0fc30f0cc0f030000c3c030f30c3cf30
noncomputable def c67tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfcc00307ccccf3c33c0ccf0f33c00cf3030cff0f0fc00ff0f3fc3c30c
noncomputable def c67tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c67tll c67tlr
noncomputable def c67trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c803320c3343ccd03cc80fc10ff0433c103304fcc13cf04ffc1
noncomputable def c67trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00c3cfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c67tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c67trl c67trr
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c67t⟩
theorem c67tll_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tll.values = true := by
  decide +kernel
theorem c67tlr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tlr.values = true := by
  decide +kernel
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c67tll c67tlr (by decide +kernel) c67tll_closed c67tlr_closed
theorem c67trl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trl.values = true := by
  decide +kernel
theorem c67trr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trr.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c67trl c67trr (by decide +kernel) c67trl_closed c67trr_closed
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 3845355337
noncomputable def c68tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc3cc303f0c0f030000c0c030f00c0cc30
noncomputable def c68tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c0c0f0f03c0ff303ccc0cf30f3cc000f0
noncomputable def c68tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246576) c68tlll c68tllr
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x307c3ccf3f33c0ccf0c33cf0cf3333c00c33fc3cff0f0fc3ccf000fc0c3f003fc3cc0c
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52464) c68tll c68tlr
noncomputable def c68trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff04f3c103f0403c13c3043cc13f30433c1
noncomputable def c68trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c830f2033c80f320c3343ccd00cc800f2
noncomputable def c68trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c68trll c68trlr
noncomputable def c68trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3cf3ce3ff38f0ce0fc38ff0e3f338f30e00c38330e0f0383ff20c038f00e3f0380f0e
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c68t⟩
theorem c68tlll_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tlll.values = true := by
  decide +kernel
theorem c68tllr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tllr.values = true := by
  decide +kernel
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246576) c68tlll c68tllr (by decide +kernel) c68tlll_closed c68tllr_closed
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52464) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trll_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trll.values = true := by
  decide +kernel
theorem c68trlr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trlr.values = true := by
  decide +kernel
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c68trll c68trlr (by decide +kernel) c68trll_closed c68trlr_closed
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trr.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 2) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 7685355337
noncomputable def c69tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c3ccf0303c3cf303fcc3c0f0f0cc3cc303f0c0f030000c3c030030c0f330
noncomputable def c69tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ccf3f33c0ccf0c33cf0cf3333cff0f00300ff030fc3c3f033fc3cc0c
noncomputable def c69tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c69tll c69tlr
noncomputable def c69trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c803320c3343ccd03cc80fc10ff0433c13c304fcc13cf04ffc1
noncomputable def c69trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00c3cfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c69tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c69trl c69trr
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c69t⟩
theorem c69tll_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tll.values = true := by
  decide +kernel
theorem c69tlr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlr.values = true := by
  decide +kernel
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c69tll c69tlr (by decide +kernel) c69tll_closed c69tlr_closed
theorem c69trl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trl.values = true := by
  decide +kernel
theorem c69trr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trr.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c69trl c69trr (by decide +kernel) c69trl_closed c69trr_closed
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 8965355337
noncomputable def c70tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xfcd4d6bda83f353daf6a0fcd401bda83f3535ed6a0fcd4f7b5a83f350daf6a0fcd4f6b5a83f350dad6a0fcd4d6b5a83f3500036a000000000600f150000180fcd401b5a83f350ded6a0
noncomputable def c70tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf150dad43c3c54d6b50f0f15000343c01e2d7a36a0078bde8da83c5401b50f0078b5a8da801e2f6a36a00788068da8fcd4d7bda83f353def6a001e236a36a00788de8da8
noncomputable def c70tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4343568725664) c70tlll c70tllr
noncomputable def c70tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8fec36b5fc23fb35ad7f001ec000dfc0f1535ef43c3c54f7bd0f23fb006d7f03c54f6bd0f0f150daf43c3c54d6bd0f0f153ded43c3c5437b50f0f1535ed43c3c5401bd0f0f150def43c
noncomputable def c70tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb3def7f001ecf7bdfc000b35ef7f0002c37bdfc007b0def7f001ecd7bdfc0f1b0daf7f03c6cd6bdfc23fb3ded7f08fec37b5fc23fb35ed7f0002c01bdfc0f1b3daf7f0
noncomputable def c70tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2472623658992) c70tlrl c70tlrr
noncomputable def c70tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036493968444) c70tll c70tlr
noncomputable def c70trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe01bf964f1f8dafe59000ed46e9163f9bdede29000e346e914003bd1ba458fe637b78a63f9b5ade298fe6f6b78a63f9806de290001ba608040788003e298fe636b78a63f9b5ede29
noncomputable def c70trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xdfcb1e0000f7f2c7800380038920000f7f0e08078800050e000fba62248003bdefe5900000190e08078b5efe593c7ef6bf9640000defe590000f7bf9640005304382
noncomputable def c70trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1039304162905) c70trll c70trlr
noncomputable def c70trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf1f8d1b9d23c7ed46e748f1fb5bcb4e000ef7f2d18f1f8dbcb4e3c7ef6f2d38078b5ef53e01e2f7bd4f8078bdaf53e01e236bd4f8078b5af53e01e237bd4f8003807cb46
noncomputable def c70trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x78b5fcb7e00008dd307c003b5ef8f28fe6f7a15b80038def8f2000ef7be3ca3f9bda856e8fe637a15ba3f98da856e01e28dd3f8a3f9806856e8fe6d6a15ba3f9b5e856e
noncomputable def c70trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1039311944146) c70trrl c70trrr
noncomputable def c70tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346928446) c70trl c70trr
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 28 3 5 0x7a36d46c68dee9846e8f7bdaf78def7b5ed6bc6d7806f7bdad7b46f6bdad6b5a36b4036bde86bd037a1ed435a81b5001a00018000), (unpackWindows 5 3 5 0x1e3f8fe603c40038000), c70t⟩
theorem c70tlll_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tlll.values = true := by
  decide +kernel
theorem c70tllr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tllr.values = true := by
  decide +kernel
theorem c70tll_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4343568725664) c70tlll c70tllr (by decide +kernel) c70tlll_closed c70tllr_closed
theorem c70tlrl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tlrl.values = true := by
  decide +kernel
theorem c70tlrr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tlrr.values = true := by
  decide +kernel
theorem c70tlr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2472623658992) c70tlrl c70tlrr (by decide +kernel) c70tlrl_closed c70tlrr_closed
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036493968444) c70tll c70tlr (by decide +kernel) c70tll_closed c70tlr_closed
theorem c70trll_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trll.values = true := by
  decide +kernel
theorem c70trlr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trlr.values = true := by
  decide +kernel
theorem c70trl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1039304162905) c70trll c70trlr (by decide +kernel) c70trll_closed c70trlr_closed
theorem c70trrl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trrl.values = true := by
  decide +kernel
theorem c70trrr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trrr.values = true := by
  decide +kernel
theorem c70trr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1039311944146) c70trrl c70trrr (by decide +kernel) c70trrl_closed c70trrr_closed
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346928446) c70trl c70trr (by decide +kernel) c70trl_closed c70trr_closed
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 2) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 10245355337
noncomputable def c71tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc3f33000cc0c330f0cc3cc303f0c0f030000c3c030fc0c3fc30
noncomputable def c71tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccf000fc3c0f0033c0ccf0ffcc000f033cc3cf303fcc0c0f0
noncomputable def c71tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3888) c71tlll c71tllr
noncomputable def c71tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccccf0f33c30cf3c33c0ccf3fc3c00cf0fc00ff033fc3cc0c
noncomputable def c71tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c1fcf07fcc100f0433c1033043cc100304f0c1fc304fcc1
noncomputable def c71tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249804) c71tlrl c71tlrr
noncomputable def c71tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c71tll c71tlr
noncomputable def c71trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc833323f337fccd030c8f0cdfc337ffc10ff04ffc10c3343ccd
noncomputable def c71trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00efc038f3f20ffc8fff20f3c8fcf20fcc830f23c3c833f2
noncomputable def c71trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c71trll c71trlr
noncomputable def c71trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0effc3bf30e03c383f0e00c38330e0f038fc0eff038f30e
noncomputable def c71trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3fffce00c3c330f3cf3bf3cefc338fcceff338ffce
noncomputable def c71trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c71trrl c71trrr
noncomputable def c71tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c71trl c71trr
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c71t⟩
theorem c71tlll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlll.values = true := by
  decide +kernel
theorem c71tllr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tllr.values = true := by
  decide +kernel
theorem c71tll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3888) c71tlll c71tllr (by decide +kernel) c71tlll_closed c71tllr_closed
theorem c71tlrl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlrl.values = true := by
  decide +kernel
theorem c71tlrr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlrr.values = true := by
  decide +kernel
theorem c71tlr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249804) c71tlrl c71tlrr (by decide +kernel) c71tlrl_closed c71tlrr_closed
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c71tll c71tlr (by decide +kernel) c71tll_closed c71tlr_closed
theorem c71trll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trll.values = true := by
  decide +kernel
theorem c71trlr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trlr.values = true := by
  decide +kernel
theorem c71trl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c71trll c71trlr (by decide +kernel) c71trll_closed c71trlr_closed
theorem c71trrl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trrl.values = true := by
  decide +kernel
theorem c71trrr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trrr.values = true := by
  decide +kernel
theorem c71trr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c71trrl c71trrr (by decide +kernel) c71trrl_closed c71trrr_closed
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c71trl c71trr (by decide +kernel) c71trl_closed c71trr_closed
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
