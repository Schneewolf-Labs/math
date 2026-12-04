import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c2291M : Machine 4 := unpackMachine4 4366717207
noncomputable def c2291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d0cf7cc000c403d3c03f000000c00f000cc0
noncomputable def c2291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0030c0c0c33cc800e00c8c320cc830e
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2291t⟩
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tl.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tr.values = true := by
  decide +kernel
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 4430717207
noncomputable def c2292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e000cc3d0003c0000c4c32
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2292t⟩
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  decide +kernel
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 4942717207
noncomputable def c2293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4cf1f3c4c3dc0c40f10003c0000c70f1
noncomputable def c2293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff038033003b00e303b033
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2293t⟩
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tl.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tr.values = true := by
  decide +kernel
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 5070717207
noncomputable def c2294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03303cc3f330f4c320003c0000c400e
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2294t⟩
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  decide +kernel
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 3861117207
noncomputable def c2295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30c800e00c4000f000c3d
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2295t⟩
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  decide +kernel
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 3864317207
noncomputable def c2296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30c800e00c4000f000c3d
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2296t⟩
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  decide +kernel
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 4251517207
noncomputable def c2297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dfc03cc000c43000000c00f000f00
noncomputable def c2297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c30e030cf323cf403230c800e
noncomputable def c2297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2297tl c2297tr
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2297t⟩
theorem c2297tl_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tl.values = true := by
  decide +kernel
theorem c2297tr_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tr.values = true := by
  decide +kernel
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2297tl c2297tr (by decide +kernel) c2297tl_closed c2297tr_closed
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 4443517207
noncomputable def c2298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df30003100f4f000000c00f003f00
noncomputable def c2298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf000c303030c00e00c8c323cc830e
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2298t⟩
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tl.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tr.values = true := by
  decide +kernel
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 3934717207
noncomputable def c2299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e000cc3d0003c0000c4c32
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2299t⟩
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  decide +kernel
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 4254717207
noncomputable def c2300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e000cc3d0003c0000c4c32
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2300t⟩
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  decide +kernel
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 4318717207
noncomputable def c2301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e000cc3d0003c0000c4c32
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2301t⟩
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  decide +kernel
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 4382717207
noncomputable def c2302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc000c403d3c03f000000c00f000cc0
noncomputable def c2302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c30e000c0c30cc8f323cf403230c800e
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2302t⟩
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tl.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tr.values = true := by
  decide +kernel
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 4446717207
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e000cc3d0003c0000c4c32
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 4261117207
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31fc00cc0f3003000000c00f000f00
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f833e030cc3230f433d3cf4f32
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 4389117207
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3303cc000c4f000000c00f003f00
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f833e030c3320cf4f3d30c8f32
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 4453117207
noncomputable def c2306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc000c403d3c03f000000c00f000cc0
noncomputable def c2306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf000c303030c03e3cf4c323cc833e
noncomputable def c2306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2306tl c2306tr
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2306t⟩
theorem c2306tl_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tl.values = true := by
  decide +kernel
theorem c2306tr_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tr.values = true := by
  decide +kernel
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2306tl c2306tr (by decide +kernel) c2306tl_closed c2306tr_closed
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 5093117207
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3033cc3200f80f300c403d0000c00f000c3d
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 3880317207
noncomputable def c2308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccfc0fbc3200f80cff0f4c3130f40310003c00c0c4c32
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2308t⟩
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  decide +kernel
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 3883517207
noncomputable def c2309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30c803e00c4000f000c3d
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2309t⟩
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  decide +kernel
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 3950717207
noncomputable def c2310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d30c7c3130f40310003000f003031
noncomputable def c2310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333cc03f0c803ec0f80cf
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2310t⟩
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tl.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tr.values = true := by
  decide +kernel
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 4398717207
noncomputable def c2311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e300cc3d0003c0000c4c32
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2311t⟩
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  decide +kernel
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 4462717207
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc83c3d00cf4303d000c4003d030f430c00cc00f3000f00000000c000f0003f0003cc0
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c000f0303c00c300c0c33030330c0c030000c3003000f80c320f0c80332030f83c03
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 4590717207
noncomputable def c2313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30ccc3d0003c0000c4c32
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2313t⟩
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  decide +kernel
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 4974717207
noncomputable def c2314tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d3fc7ff100f70310fc7c000000c0000c73f1
noncomputable def c2314tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb0fe30c803ec0f8ffdfff43fd03f70fdcff7032
noncomputable def c2314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2314tll c2314tlr
noncomputable def c2314trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f3c3cccf3f3cfffe30cf3fef3f83fe3ff80f3
noncomputable def c2314trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfffccc0ff03cccf
noncomputable def c2314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2314trl c2314trr
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2314t⟩
theorem c2314tll_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tll.values = true := by
  decide +kernel
theorem c2314tlr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tlr.values = true := by
  decide +kernel
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2314tll c2314tlr (by decide +kernel) c2314tll_closed c2314tlr_closed
theorem c2314trl_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314trl.values = true := by
  decide +kernel
theorem c2314trr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314trr.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2314trl c2314trr (by decide +kernel) c2314trl_closed c2314trr_closed
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 5038717207
noncomputable def c2315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300fe300f800fe000f8c0320c0cb003e0c0f70031300f4f000000033000000c7303d
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33f30cfc033f300f0033cc0cfcc3cf30330c3ccc3fe00ffb03fe0c0cc300f
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c2315t⟩
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tl.values = true := by
  decide +kernel
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 5102717207
noncomputable def c2316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30ccc3d0003c0000c4c32
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2316t⟩
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  decide +kernel
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 3893117227
noncomputable def c2317tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12b489f493c4ad2000a4f005489f493c4ad2fa3e8c00003e8fa300152fa3e8c0054800293c0152013e8c169900003080000013e8c12b480001000000000040005480001002a640000c212b4804fa30
noncomputable def c2317tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d1f48a52a5627d229569589f48a55a56000a29400280028a52a56000a29400289f48a5000027d0a056993e8f35000000008a05699004f3504ad347d24f0a99004f3502a64fa3cd4000051f4281
noncomputable def c2317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22768732476) c2317tll c2317tlr
noncomputable def c2317trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x600027c62a56fa3d269695be8f49a2a56013d268a95800049a5a560001269695804f49a4ad347997252b489e65c9015347997252b480065c95a5747d229405480065c901522799724002800048a
noncomputable def c2317trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12b4be9162f4ad201458bc054be9162f0000fa4585c002be8f4d20000014585c054805162f5a5947d1f1800651f47c62a5947d1f18a9609f47c65a580009f1800609f47c65a5827d1f18002804f4d2
noncomputable def c2317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727460095942) c2317trl c2317trr
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727411804325) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x28fa09f47d1e013c0010000), (unpackWindows 6 3 5 0x1695952b4ad202a40028000), c2317t⟩
theorem c2317tll_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tll.values = true := by
  decide +kernel
theorem c2317tlr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tlr.values = true := by
  decide +kernel
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22768732476) c2317tll c2317tlr (by decide +kernel) c2317tll_closed c2317tlr_closed
theorem c2317trl_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317trl.values = true := by
  decide +kernel
theorem c2317trr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317trr.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727460095942) c2317trl c2317trr (by decide +kernel) c2317trl_closed c2317trr_closed
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727411804325) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 3893117247
noncomputable def c2318tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc40031f00c40331f0300f00c00000f00000303f00c
noncomputable def c2318tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033c003ec00f800cfcc0c830f20c0f7303d0c0cbf0f2
noncomputable def c2318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c2318tl c2318tr
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2318t⟩
theorem c2318tl_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tl.values = true := by
  decide +kernel
theorem c2318tr_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tr.values = true := by
  decide +kernel
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c2318tl c2318tr (by decide +kernel) c2318tl_closed c2318tr_closed
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 3893117327
noncomputable def c2319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e033cc320cc4c3d33c8c0cf0300c00003c000030031
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2319t⟩
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  decide +kernel
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 3893117347
noncomputable def c2320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e033cc3d30c8cf2f0300310003c000300331
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2320t⟩
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320t.values = true := by
  decide +kernel
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 3893117467
noncomputable def c2321tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c4e000a2d005389b28b4000001364a0000364d928014e000a2d0f13804d920014ed936480f138000100000000004000538000100014e0136480f13b64d920
noncomputable def c2321tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x89e226c9e74002c9b279d89e20009e7400289b279d29e226c9e7400049b2281000a0009e740000002281014f26ca2d0f13c9b28b4000026c8a04a78800279d
noncomputable def c2321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036036810932) c2321tll c2321tlr
noncomputable def c2321trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x29d126c9afa27449b26be29d026c9afa27409b26be001426c9af8a7400026be89d00009af8a78800038a89e326c9e74002800038a89e20000e2800500026be
noncomputable def c2321trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x14ed93d11cf13b64f4470000d93d45c053804f4473c4e013d11ca78b64d3ca89e2d934f2a278804d3ca000a0134f28a78804d3ca000ad934f28000004f517
noncomputable def c2321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1419454142) c2321trl c2321trr
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 719618516893) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x24d909b26c9a01340010000), (unpackWindows 6 3 5 0x227894f13c4e029c0028000), c2321t⟩
theorem c2321tll_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tll.values = true := by
  decide +kernel
theorem c2321tlr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tlr.values = true := by
  decide +kernel
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036036810932) c2321tll c2321tlr (by decide +kernel) c2321tll_closed c2321tlr_closed
theorem c2321trl_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321trl.values = true := by
  decide +kernel
theorem c2321trr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321trr.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1419454142) c2321trl c2321trr (by decide +kernel) c2321trl_closed c2321trr_closed
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 719618516893) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 3893117527
noncomputable def c2322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff03c00003c000303c3c
noncomputable def c2322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cff200f8c3200c433130f4cf2
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2322t⟩
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tl.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tr.values = true := by
  decide +kernel
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 3893117547
noncomputable def c2323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ffc00c43310f03c3c0003c000303cfc
noncomputable def c2323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03f83fe033cff23ff4c3233c803e
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2323t⟩
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tl.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tr.values = true := by
  decide +kernel
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 3893117567
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffc0f03c3c0003c000300cfc
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccfe0ff8ffe0fc8ff230f4c3233c803e
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 4152317207
noncomputable def c2325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3033cc3200f8c3e03c4c3d0003c0000c40fd
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2325t⟩
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  decide +kernel
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 4280317207
noncomputable def c2326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dff0003103c7f000003c000c03cc0
noncomputable def c2326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cf8f3e0f0c03e03f4c323cc8c3e
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2326t⟩
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tl.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tr.values = true := by
  decide +kernel
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 4472317207
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f130f4f3df303fc00003c00fc00031
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf000c3030f0c33e3cc803e30f8f3e
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 4792317207
noncomputable def c2328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303e30c803e0ff40fd33f4ffd3fc4cf10fc40310003c0003c4c3d
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033fffe0fccccfcffbcfe0ffb0fef0f80fe33f8ffe
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2328t⟩
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tl.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 3899517227
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4c31f0c4c3d3033c0c0003000f000031
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc0f80cf333fcf2f0c80f233c803e
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 3899517247
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf03cb0f200fb03130f4c0c0003c0000c4c32
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 3899517327
noncomputable def c2331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3203c803e30300310003c000030c3d
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2331t⟩
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  decide +kernel
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 3899517367
noncomputable def c2332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80f200f80310003c003030c3d
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2332t⟩
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  decide +kernel
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 3899517427
noncomputable def c2333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80f200f80310003c0030f0c3d
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2333t⟩
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  decide +kernel
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 3899517447
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0c4c3df0f7c3c0003c0030f0031
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333c03e03c8cf2f3cb03e
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 3899517467
noncomputable def c2335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c3df0f7c3c0003c0030f0031
noncomputable def c2335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333c03e03c8cf2f3cb03e
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2335t⟩
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tl.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tr.values = true := by
  decide +kernel
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 3899517527
noncomputable def c2336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c0003c000f000fc
noncomputable def c2336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c8ff200f8c3200c433130f40f2
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2336t⟩
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tl.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tr.values = true := by
  decide +kernel
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 3899517567
noncomputable def c2337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff80cf00f80f20fc80fe30f4ffc00c4c3c0003c0033f0c32
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2337t⟩
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  decide +kernel
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 3899517587
noncomputable def c2338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80f200f80310003c0030f0c3d
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2338t⟩
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  decide +kernel
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 4286717207
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf00f8c323cc833e30f7cc000c43000003c00fc00f3d
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 4478717207
noncomputable def c2340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0c0c0c30cf8f3200f80033cf403130f7f000003c00f300c32
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2340t⟩
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  decide +kernel
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 5185917207
noncomputable def c2341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003cc3d0003c0000c4c32
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2341t⟩
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  decide +kernel
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 5368317207
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd00c803d30f40fd00c40f10000c00f0003f1
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c003030c3c333f83fe00f8c3e03f8ffe
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 5505917207
noncomputable def c2343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003cc3d0003c0000c4c32
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2343t⟩
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  decide +kernel
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 5569917207
noncomputable def c2344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003cc3d0003c0000c4c32
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2344t⟩
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  decide +kernel
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 5633917207
noncomputable def c2345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d0cf7cc000c403d3c03f000000c00f000cc0
noncomputable def c2345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0c3003c30f3cc800300c8c320cc8303
noncomputable def c2345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2345tl c2345tr
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2345t⟩
theorem c2345tl_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tl.values = true := by
  decide +kernel
theorem c2345tr_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tr.values = true := by
  decide +kernel
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2345tl c2345tr (by decide +kernel) c2345tl_closed c2345tr_closed
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 5953917207
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c033003cc3d0003c0000c4c32
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 6145917247
noncomputable def c2347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc70310cc7331c303c0c0003c000300031
noncomputable def c2347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cff3c8033f0f4c3233c800f
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2347t⟩
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tl.values = true := by
  decide +kernel
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tr.values = true := by
  decide +kernel
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 6145917447
noncomputable def c2348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc7f31f0c4331ccc7c3c00c40c00003c00c303031
noncomputable def c2348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc03c0cfc33fcf200cfc32f0f4c3233c800f
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2348t⟩
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tl.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tr.values = true := by
  decide +kernel
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 6145917467
noncomputable def c2349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc4c3d0cc73313cc7c3c00c40c00003c00c303031
noncomputable def c2349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cff3c803330cbc3233c800f
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2349t⟩
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tl.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tr.values = true := by
  decide +kernel
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 6145917547
noncomputable def c2350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00ccc3233c800f30f40310cc40c00003c00f0f0cfd
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2350t⟩
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  decide +kernel
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 6213117207
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c3103c70f100c70310003000f000c31
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf00cc00f30cbc32303b00f
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 6216317207
noncomputable def c2352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c03330c8c0e003c0f1c3c40310003c00c0c4c3d
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2352t⟩
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  decide +kernel
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 6219517207
noncomputable def c2353tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f4ff10fc73f1ffc703103c7c000000c0000c70f1
noncomputable def c2353tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30380ce30c800ec03bffd00cb3fdf0f43fd3ff7032
noncomputable def c2353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2353tll c2353tlr
noncomputable def c2353trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cc3f303cf0f333ccfceff383ce333bccecf38033
noncomputable def c2353trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33c00f3fcfff3c03cccf
noncomputable def c2353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2353trl c2353trr
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2353t⟩
theorem c2353tll_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tll.values = true := by
  decide +kernel
theorem c2353tlr_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tlr.values = true := by
  decide +kernel
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2353tll c2353tlr (by decide +kernel) c2353tll_closed c2353tlr_closed
theorem c2353trl_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353trl.values = true := by
  decide +kernel
theorem c2353trr_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353trr.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2353trl c2353trr (by decide +kernel) c2353trl_closed c2353trr_closed
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 6245117207
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3e00cc00f03c4c3d0003c0000c4c32
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 6248317207
noncomputable def c2355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c70f130f70310003c0000c7c31
noncomputable def c2355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c00ff0c8c3e00cf00f
noncomputable def c2355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2355tl c2355tr
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2355t⟩
theorem c2355tl_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tl.values = true := by
  decide +kernel
theorem c2355tr_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tr.values = true := by
  decide +kernel
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2355tl c2355tr (by decide +kernel) c2355tl_closed c2355tr_closed
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 6251517207
noncomputable def c2356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4c3df0f70310003c0000c40f1
noncomputable def c2356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333f00f30f8033003c0cf
noncomputable def c2356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2356tl c2356tr
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2356t⟩
theorem c2356tl_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tl.values = true := by
  decide +kernel
theorem c2356tr_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tr.values = true := by
  decide +kernel
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2356tl c2356tr (by decide +kernel) c2356tl_closed c2356tr_closed
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 6273917227
noncomputable def c2357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4c31f0c4c3d30300310003000f003031
noncomputable def c2357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf00cc00ff0c80f2c3cb00f
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2357t⟩
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tl.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tr.values = true := by
  decide +kernel
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 6273917247
noncomputable def c2358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c03303cb0f2003f03130f4c0c0003c0000c4c32
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2358t⟩
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  decide +kernel
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 6273917287
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3df0f4c32f0300310003c003033031
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc0cc00f33cbcf200cf00f
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 6273917327
noncomputable def c2360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033cc3203c803330300310003c000030c3d
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2360t⟩
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  decide +kernel
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 6273917347
noncomputable def c2361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d0cf4ccc00c403df300c0c0003c00fc00f0c
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f3003c30f0fc803330c8f3203c8333
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2361t⟩
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tl.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 6273917387
noncomputable def c2362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f200cc00f00c4c3d0003c003030c32
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2362t⟩
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362t.values = true := by
  decide +kernel
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 6273917427
noncomputable def c2363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f200cc00f00c4c3d0003c0030f0c32
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2363t⟩
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  decide +kernel
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 6273917447
noncomputable def c2364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0c4c3df0f40310003c0030f3031
noncomputable def c2364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c00f03cb0f200cf00f
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2364t⟩
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tl.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tr.values = true := by
  decide +kernel
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 6273917467
noncomputable def c2365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3230f7c3d30c80310003c0030f3031
noncomputable def c2365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333f00fc3c8033003c0cf
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2365t⟩
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tl.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tr.values = true := by
  decide +kernel
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 6273917527
noncomputable def c2366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c0003c000f000fc
noncomputable def c2366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cff200cc00f30c80f200c433130f4cf2
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2366t⟩
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tl.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tr.values = true := by
  decide +kernel
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 6273917547
noncomputable def c2367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c3f3003c3f230c80f200cc0fd00c4c3d33f0000f000c3c3ff03fd
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2367t⟩
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  decide +kernel
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 6273917587
noncomputable def c2368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f200cc00f00c4c3d0003c0030f0c32
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2368t⟩
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  decide +kernel
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 7681917207
noncomputable def c2369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32033cc3d3cf4c32fc03cc00003c000c00031
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2369t⟩
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  decide +kernel
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 8961917227
noncomputable def c2370tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16a0009d112b48a2c7444ad20009d1169745919302d5d16464c2ab480027445a5c01464c169700003082d5c0000c212b48000100000000004000548000100aad20000400b570051930
noncomputable def c2370tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb558a2c8a55a56c8b2294b5580028a5000a000a29569580028a55a5628b22940000002281000028b0a06ab4b22c744016a28b1d112b4b22c744016ac8b1d10000322c281
noncomputable def c2370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2934681290564) c2370tll c2370tlr
noncomputable def c2370trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5a560001268b55800049a000ac8b235405ab2325b9000a28b2354002800048a4ad2c8c96e6ab48a325b9016a28c96e405a80065b94ad200196e6ab480065b94ad228c96e6ab4b2325b9
noncomputable def c2370trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ab4c59162f016b16458bc05a805162f4ad201458beab4805162f4ad316458bcb55c5914ca0000014585cb5580514ca000b1646ac969580514ca5a5716453280004591617
noncomputable def c2370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671423154) c2370trl c2370trr
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778918086821) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22c88051645828b00010000), (unpackWindows 7 3 5 0x2d4b55ad2baad295a40028000), c2370t⟩
theorem c2370tll_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370tll.values = true := by
  decide +kernel
theorem c2370tlr_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370tlr.values = true := by
  decide +kernel
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2934681290564) c2370tll c2370tlr (by decide +kernel) c2370tll_closed c2370tlr_closed
theorem c2370trl_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370trl.values = true := by
  decide +kernel
theorem c2370trr_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370trr.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671423154) c2370trl c2370trr (by decide +kernel) c2370trl_closed c2370trr_closed
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778918086821) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 8961917247
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc7c03100cc7f00c00000f0003c0300031
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033ff0f20033f30320c0f7303d0c0c830f2
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 9025917267
noncomputable def c2372tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf033cc0003300c3c03f000000c00f000cc0
noncomputable def c2372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73313cc7f3100c7031cc30f0cfc30331
noncomputable def c2372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2372tll c2372tlr
noncomputable def c2372trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccb03230c83323cf7f3df0f433dccf4032
noncomputable def c2372trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcc3033f0cf030f0c3c3c8cf2f3c8cc3
noncomputable def c2372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2372trl c2372trr
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2372t⟩
theorem c2372tll_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tll.values = true := by
  decide +kernel
theorem c2372tlr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tlr.values = true := by
  decide +kernel
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2372tll c2372tlr (by decide +kernel) c2372tll_closed c2372tlr_closed
theorem c2372trl_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372trl.values = true := by
  decide +kernel
theorem c2372trr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372trr.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2372trl c2372trr (by decide +kernel) c2372trl_closed c2372trr_closed
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 9089917267
noncomputable def c2373tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33cc03033c0c3c03f000000c00f000cc0
noncomputable def c2373tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc403dc0f733100c70310cc4f31
noncomputable def c2373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2373tll c2373tlr
noncomputable def c2373trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f230cb3323ccbf3d0cf733d3cf7032
noncomputable def c2373trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333ccc3f3c80c3c30fcc3
noncomputable def c2373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2373trl c2373trr
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2373t⟩
theorem c2373tll_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tll.values = true := by
  decide +kernel
theorem c2373tlr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tlr.values = true := by
  decide +kernel
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2373tll c2373tlr (by decide +kernel) c2373tll_closed c2373tlr_closed
theorem c2373trl_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373trl.values = true := by
  decide +kernel
theorem c2373trr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373trr.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2373trl c2373trr (by decide +kernel) c2373trl_closed c2373trr_closed
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 9217917267
noncomputable def c2374tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c2374tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf403dc0f4c3dccc4f3130c7c310cc7f31
noncomputable def c2374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2374tll c2374tlr
noncomputable def c2374trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8f32fccb0f230cbc323cf7f3dc0cb332
noncomputable def c2374trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f30f033f0cf003f00fc30ccc3f30c30f
noncomputable def c2374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2374trl c2374trr
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2374t⟩
theorem c2374tll_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tll.values = true := by
  decide +kernel
theorem c2374tlr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tlr.values = true := by
  decide +kernel
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2374tll c2374tlr (by decide +kernel) c2374tll_closed c2374tlr_closed
theorem c2374trl_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374trl.values = true := by
  decide +kernel
theorem c2374trr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374trr.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2374trl c2374trr (by decide +kernel) c2374trl_closed c2374trr_closed
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 9345917267
noncomputable def c2375tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03030c3303cc030333003c03c000000c000c03f00
noncomputable def c2375tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3100f4331ccc4f31c0c4c313c33f0c00c7c31
noncomputable def c2375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c2375tll c2375tlr
noncomputable def c2375trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3230cbc32ccc8f3dfcf433d30f7c3dccf7032
noncomputable def c2375trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcc3033f0cf030f0c3c3c8cf2f3c8cc3
noncomputable def c2375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2375trl c2375trr
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2375t⟩
theorem c2375tll_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tll.values = true := by
  decide +kernel
theorem c2375tlr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tlr.values = true := by
  decide +kernel
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c2375tll c2375tlr (by decide +kernel) c2375tll_closed c2375tlr_closed
theorem c2375trl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375trl.values = true := by
  decide +kernel
theorem c2375trr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375trr.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2375trl c2375trr (by decide +kernel) c2375trl_closed c2375trr_closed
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 9409917267
noncomputable def c2376tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33cc03033c0c3c03f000000c00f000cc0
noncomputable def c2376tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc403dc0f733100c70310cc4f31
noncomputable def c2376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2376tll c2376tlr
noncomputable def c2376trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f230cb3323ccbf3d0cf733d3cf7032
noncomputable def c2376trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333ccc3f3c80c3c30fcc3
noncomputable def c2376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2376trl c2376trr
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2376t⟩
theorem c2376tll_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tll.values = true := by
  decide +kernel
theorem c2376tlr_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tlr.values = true := by
  decide +kernel
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2376tll c2376tlr (by decide +kernel) c2376tll_closed c2376tlr_closed
theorem c2376trl_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376trl.values = true := by
  decide +kernel
theorem c2376trr_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376trr.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2376trl c2376trr (by decide +kernel) c2376trl_closed c2376trr_closed
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 9537917267
noncomputable def c2377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c31c0c4c31fc33c0c3c30031f303f003303c000000c003c00c0c
noncomputable def c2377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc32fcf733d3cf7032f0f703d30f7f31ccc4f3100f433d
noncomputable def c2377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2377tll c2377tlr
noncomputable def c2377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0c0c3cc0fc030c0cf03c00fcf2000f0f23ccbf3233c8c03
noncomputable def c2377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033cf0ffc3f0cf0c3cc0ff03c00f330fcc3c03f30f
noncomputable def c2377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c2377trl c2377trr
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2377t⟩
theorem c2377tll_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tll.values = true := by
  decide +kernel
theorem c2377tlr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tlr.values = true := by
  decide +kernel
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2377tll c2377tlr (by decide +kernel) c2377tll_closed c2377tlr_closed
theorem c2377trl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377trl.values = true := by
  decide +kernel
theorem c2377trr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377trr.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c2377trl c2377trr (by decide +kernel) c2377trl_closed c2377trr_closed
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 9665917267
noncomputable def c2378tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33cc03033c0c3c03f000000c00f000cc0
noncomputable def c2378tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc403dc0f733100c70310cc4f31
noncomputable def c2378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2378tll c2378tlr
noncomputable def c2378trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f230cb3323ccbf3d0cf733d3cf7032
noncomputable def c2378trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333ccf3f3c80f3c3cfcf3
noncomputable def c2378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2378trl c2378trr
noncomputable def c2378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2378tl c2378tr
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2378t⟩
theorem c2378tll_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tll.values = true := by
  decide +kernel
theorem c2378tlr_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tlr.values = true := by
  decide +kernel
theorem c2378tl_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2378tll c2378tlr (by decide +kernel) c2378tll_closed c2378tlr_closed
theorem c2378trl_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378trl.values = true := by
  decide +kernel
theorem c2378trr_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378trr.values = true := by
  decide +kernel
theorem c2378tr_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2378trl c2378trr (by decide +kernel) c2378trl_closed c2378trr_closed
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2378tl c2378tr (by decide +kernel) c2378tl_closed c2378tr_closed
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 9729917267
noncomputable def c2379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33cc03033c0c3c03f000000c00f000cc0
noncomputable def c2379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc403dc0f733100c70310cc4f31
noncomputable def c2379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2379tll c2379tlr
noncomputable def c2379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f230cb3323ccbf3d0cf733d3cf7032
noncomputable def c2379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333ccf3f3c80f3c3cfcf3
noncomputable def c2379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2379trl c2379trr
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2379t⟩
theorem c2379tll_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tll.values = true := by
  decide +kernel
theorem c2379tlr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tlr.values = true := by
  decide +kernel
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2379tll c2379tlr (by decide +kernel) c2379tll_closed c2379tlr_closed
theorem c2379trl_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379trl.values = true := by
  decide +kernel
theorem c2379trr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379trr.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2379trl c2379trr (by decide +kernel) c2379trl_closed c2379trr_closed
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 9857917267
noncomputable def c2380tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc33cc03033c0c3c03f000000c00f000cc0
noncomputable def c2380tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf703d30f7c3d3cc7f31c0c4331ccc403d
noncomputable def c2380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2380tll c2380tlr
noncomputable def c2380trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0f233cbcf230cb3323cf7f3dc0c8f32
noncomputable def c2380trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff03cf0f33cfcf3303ff0f
noncomputable def c2380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c2380trl c2380trr
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2380t⟩
theorem c2380tll_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tll.values = true := by
  decide +kernel
theorem c2380tlr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tlr.values = true := by
  decide +kernel
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2380tll c2380tlr (by decide +kernel) c2380tll_closed c2380tlr_closed
theorem c2380trl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380trl.values = true := by
  decide +kernel
theorem c2380trr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380trr.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c2380trl c2380trr (by decide +kernel) c2380trl_closed c2380trr_closed
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 10177917267
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7800029a5000029b8a040004d74695000a000a69405b800284c000000004000548000100bc1200004000000002281
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28a6ba5f0000ba34e0c0000053717016e014d70c00034e73832de000012280028053bba0000739ce0c00051a7383
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089802) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4d7400a6ba34535d1a769ce739c0010000), (unpackWindows 4 3 5 0x16e5bc00028000), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089802) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 9089917287
noncomputable def c2382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc40331c0cc7c331fc030003100000f0003c0330031
noncomputable def c2382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033fc0030033f00cf0c3cb30f20c0f7303d0c0cbf0f2
noncomputable def c2382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c2382tl c2382tr
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2382t⟩
theorem c2382tl_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tl.values = true := by
  decide +kernel
theorem c2382tr_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tr.values = true := by
  decide +kernel
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c2382tl c2382tr (by decide +kernel) c2382tl_closed c2382tr_closed
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 9473917287
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf4c3d00c4331f0f7cc0f033f000003c003303f0c
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f0c3cc0c0c3033ff3233c833230cbc323ccb003
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 9729917287
noncomputable def c2384tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3313ccc7f30c000c730313c033f00c00000f000fc000f30c
noncomputable def c2384tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33d0c0c8333dcccf4f33dfc0f4033d0c0f7303d3c0f7c33d
noncomputable def c2384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c2384tll c2384tlr
noncomputable def c2384trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcf30033c0cf3f33ccfcf3ff3cbc0330c3cbf0f20f3cbc0f3
noncomputable def c2384trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff33c3ccfcf33cfccffc33c0ccf0c33f30cf3c33fcccf
noncomputable def c2384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245967) c2384trl c2384trr
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2384t⟩
theorem c2384tll_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tll.values = true := by
  decide +kernel
theorem c2384tlr_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tlr.values = true := by
  decide +kernel
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c2384tll c2384tlr (by decide +kernel) c2384tll_closed c2384tlr_closed
theorem c2384trl_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384trl.values = true := by
  decide +kernel
theorem c2384trr_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384trr.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245967) c2384trl c2384trr (by decide +kernel) c2384trl_closed c2384trr_closed
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 9793917287
noncomputable def c2385tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc403313ccc7f00c00000f0003c0300031
noncomputable def c2385tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033fc0330033c30f2cc0f43032cc0cbf0f2
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2385t⟩
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tl.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tr.values = true := by
  decide +kernel
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 10113917287
noncomputable def c2386tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333f0c3333cc00003c00fc03c0c
noncomputable def c2386tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3d30c7c310cc7c3d
noncomputable def c2386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2386tll c2386tlr
noncomputable def c2386trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc83f23fc8cf2f0c8f32fccbcf2
noncomputable def c2386trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333f00fcccc0f3c3cf30f
noncomputable def c2386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2386trl c2386trr
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2386t⟩
theorem c2386tll_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tll.values = true := by
  decide +kernel
theorem c2386tlr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tlr.values = true := by
  decide +kernel
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2386tll c2386tlr (by decide +kernel) c2386tll_closed c2386tlr_closed
theorem c2386trl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386trl.values = true := by
  decide +kernel
theorem c2386trr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386trr.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2386trl c2386trr (by decide +kernel) c2386trl_closed c2386trr_closed
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 8961917327
noncomputable def c2387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2033c33130f4c323033c0c0003c000030031
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2387t⟩
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  decide +kernel
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 8961917347
noncomputable def c2388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f4c3233c80310003c00f030331
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2388t⟩
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  decide +kernel
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 8968317367
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3310c0f7333100cc433313ccc40031300c4f00c00000f000fc033c031
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cf3c03bf00e0033ff0f20c03830f20c0cb30323c3cb300e
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 8990717367
noncomputable def c2390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033cc3233c8c0e00c43310003c00f030c3d
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2390t⟩
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  decide +kernel
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 8997117367
noncomputable def c2391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3233c8c3e00c43310003c00f030c3d
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2391t⟩
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  decide +kernel
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 9000317367
noncomputable def c2392tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0009e74b14800279d000027a8a0629aaa6a64c00000008a040002a6a2818a6a27a993229a800263c016a27a99322938000100000000004000538000100016a00098f005aaa6a64c
noncomputable def c2392tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1314aa6a9c5000a0000e28002aa6a9c52c5227aa71531489ea9c52c52a9aa714058aa6a4b18a62a9a92c405889ea4b1016200092c629880024b18a6227a92c400289ea9c5
noncomputable def c2392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311172994973) c2392tll c2392tlr
noncomputable def c2392trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c520132358002bd4c8d6000a0132358b14cd53aaa4c53354eaa8b14804c8d64c52f54eaa8002bd53aaa2c52f54eaa8b14804faaa4c520000e28002804faaa4c52013eaa8002cd53aaa
noncomputable def c2392trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x58cd535278a63354d49c058bd535270162013d49e298804f5278a62f54d49c000004f5170000f54d45cb14cd4c8d64c52f532358002cd4c8d64c5335323580004d53517
noncomputable def c2392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761481447638) c2392trl c2392trr
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761417171850) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1354dea9804f54d427a80010000), (unpackWindows 6 3 5 0x229880b14c5258a40028000), c2392t⟩
theorem c2392tll_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tll.values = true := by
  decide +kernel
theorem c2392tlr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tlr.values = true := by
  decide +kernel
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311172994973) c2392tll c2392tlr (by decide +kernel) c2392tll_closed c2392tlr_closed
theorem c2392trl_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392trl.values = true := by
  decide +kernel
theorem c2392trr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392trr.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761481447638) c2392trl c2392trr (by decide +kernel) c2392trl_closed c2392trr_closed
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761417171850) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 9019517367
noncomputable def c2393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4f0cfc30cccf300c0c0003c00fc03c0c
noncomputable def c2393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe033c03e30f833e03c8cf23cf4c323cc83f2
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2393t⟩
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tl.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tr.values = true := by
  decide +kernel
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 9022717367
noncomputable def c2394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3233c8c3e00c43310003c00f030c3d
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2394t⟩
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  decide +kernel
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 9473917387
noncomputable def c2395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7f0c00c43313303cc00003c00fc03c0c
noncomputable def c2395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c80c3303c3320cf4f3d30c8f32
noncomputable def c2395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2395tl c2395tr
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2395t⟩
theorem c2395tl_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tl.values = true := by
  decide +kernel
theorem c2395tr_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tr.values = true := by
  decide +kernel
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2395tl c2395tr (by decide +kernel) c2395tl_closed c2395tr_closed
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 10113917387
noncomputable def c2396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4ccc00c4331f303c0c0003c00fc03f0c
noncomputable def c2396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03ccc0f0c3ccf23cf4c323cc83f2
noncomputable def c2396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2396tl c2396tr
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2396t⟩
theorem c2396tl_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tl.values = true := by
  decide +kernel
theorem c2396tr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tr.values = true := by
  decide +kernel
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2396tl c2396tr (by decide +kernel) c2396tl_closed c2396tr_closed
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 9473917427
noncomputable def c2397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7f3c00c43313303cc00003c00fc03c3c
noncomputable def c2397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0c3033cccf0cc8f323cf7f3d30c8cf2
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2397t⟩
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tl.values = true := by
  decide +kernel
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tr.values = true := by
  decide +kernel
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 10113917427
noncomputable def c2398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f4cfc00c4331f303c3c0003c00fc03f3c
noncomputable def c2398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0f3033cccf3cc8cf23cf7f3d30c83f2
noncomputable def c2398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2398tl c2398tr
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2398t⟩
theorem c2398tl_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tl.values = true := by
  decide +kernel
theorem c2398tr_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tr.values = true := by
  decide +kernel
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2398tl c2398tr (by decide +kernel) c2398tl_closed c2398tr_closed
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 9089917447
noncomputable def c2399tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28002cb5001127eaf14bfa8000589000127ea257f558002c9d017e000ab90000000228100000000402ab38000100015a00004000000b32281
noncomputable def c2399tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb993f5fc0003f57e232fea01664bc0003f57e73000a0167f280003f51403003927eaf77f558000382000a0001a280000059917
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25647327189) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x24fd00591665993c0010000), (unpackWindows 5 3 5 0xbf2febfaac0028000), c2399t⟩
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tl.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tr.values = true := by
  decide +kernel
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25647327189) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 9473917447
noncomputable def c2400tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b558002b9d000188eae74bda800058900000008a040000af2281000127e2254003c757d20000f7d5f480056800010000000000402ab38000100000efc4748005e8002adc
noncomputable def c2400tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xbda805792f000b793f1dc0005f574030000fc4500c00047574030000015e45c0006ae8382000a0001a2bb558000382000a000aed405e8af27d5000188a0e080028057eca
noncomputable def c2400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 112176029) c2400tl c2400tr
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1abeb11d49f8beaf1d5c02b8af27e23793c0010000), (unpackWindows 5 3 5 0xbd2f6bdaac0028000), c2400t⟩
theorem c2400tl_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400tl.values = true := by
  decide +kernel
theorem c2400tr_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400tr.values = true := by
  decide +kernel
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 112176029) c2400tl c2400tr (by decide +kernel) c2400tl_closed c2400tr_closed
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 9537917447
noncomputable def c2401tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000aed4bba8000589000127e22577558002b9d0176000ab70000000228100000000402ab38000100015a00004000000af2281
noncomputable def c2401tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb793f1bc0003f114030000015e45cbba805792f0000842100c0004508403dd560000e08002800068a000a015f7280006228403
noncomputable def c2401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25110194133) c2401tl c2401tr
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24fc005715e4fc46f27e2288a1084200010000), (unpackWindows 5 3 5 0xbb2eebbaac0028000), c2401t⟩
theorem c2401tl_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401tl.values = true := by
  decide +kernel
theorem c2401tr_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401tr.values = true := by
  decide +kernel
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25110194133) c2401tl c2401tr (by decide +kernel) c2401tl_closed c2401tr_closed
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 9857917447
noncomputable def c2402tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3f56ea5000a000b2d40005ad6ea5000127ea257f558002c9d0001ab5ba94000000228100002cc8a04056800010000000000402ab38000100017e000ab90bfa8000589
noncomputable def c2402tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4bf56b77000b993f5fc004dad6b772fea01664bc004c9fab470013ab5addc0005add4830001ab7520c0028059fcafd560000e08002800068a0000fd4520c0000059917
noncomputable def c2402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25647327189) c2402tl c2402tr
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x49fa00b2fd5b56b5ad61665993c0010000), (unpackWindows 5 3 5 0xbf2febfaac0028000), c2402t⟩
theorem c2402tl_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tl.values = true := by
  decide +kernel
theorem c2402tr_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tr.values = true := by
  decide +kernel
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25647327189) c2402tl c2402tr (by decide +kernel) c2402tl_closed c2402tr_closed
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 10113917447
noncomputable def c2403tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1df50f7194d00001c6506c74000500009b358572c00026c74585700000b090000143dc4c54000041941b1d000000002140400076506df240058400025db0014d00000200000000000080172c7000002000001cf7137c90000009b50501
noncomputable def c2403tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1cf71941fc00056d43dc871615c009b50bc00006506c90300000009b505c00076506507f00014009b8548000041b24702000140000342a15cb000007020077d065065b401df7194196d00001c4c91c0800003dc4c903
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1516286316381) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x50f71941b0026cf7196506426d43dc4dc65041941b50f000080000), (unpackWindows 6 3 6 0x58458578572c0007000140000), c2403t⟩
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tl.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tr.values = true := by
  decide +kernel
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1516286316381) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 10177917447
noncomputable def c2404tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000aed4bba8000589000127e22577558002b9d0176000ab70000000228100000000402ab38000100015a00004000000af2281
noncomputable def c2404tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb793f1bc0003f114830000015e45cbba805792f000094a520c0004529483dd560000e08002800068a000a015f7280006229483
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25110194133) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24fc005715e4fc46f27e2298a5294a40010000), (unpackWindows 5 3 5 0xbb2eebbaac0028000), c2404t⟩
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tl.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tr.values = true := by
  decide +kernel
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25110194133) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 8961917467
noncomputable def c2405tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22d8a1e86bc016227a1af22d889e86bc016287a1af005880026bc0000000040005380001008b4e00004022d880026bc
noncomputable def c2405tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6c5a27a1f1400289e87c52c5a27a1f14b16800279d000027a8a0400021ea281000a0009e75b16800279d
noncomputable def c2405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c2405tll c2405tlr
noncomputable def c2405trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c5af43e288b16804f8a26c5a013e288b16800038a2c5a87a1f15b16a1e87c5000a0000e29b16800038a
noncomputable def c2405trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b62f43d0de2d8804f4370162f43d0dc0003d0f517000a013e2a8002bd0f8aa0000013d45c058804f437
noncomputable def c2405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861529696418) c2405trl c2405trr
noncomputable def c2405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 706643909) c2405tl c2405tr
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1e87804f43d027a00010000), (unpackWindows 6 3 5 0x22d880b16c5a58b40028000), c2405t⟩
theorem c2405tll_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tll.values = true := by
  decide +kernel
theorem c2405tlr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tlr.values = true := by
  decide +kernel
theorem c2405tl_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c2405tll c2405tlr (by decide +kernel) c2405tll_closed c2405tlr_closed
theorem c2405trl_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405trl.values = true := by
  decide +kernel
theorem c2405trr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405trr.values = true := by
  decide +kernel
theorem c2405tr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861529696418) c2405trl c2405trr (by decide +kernel) c2405trl_closed c2405trr_closed
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 706643909) c2405tl c2405tr (by decide +kernel) c2405tl_closed c2405tr_closed
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 9089917487
noncomputable def c2406tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f331f00c403313ccc7f03c00000f0003c0f00031
noncomputable def c2406tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033ff0030033c30f2cc0f43032cc0cbf0f2
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2406t⟩
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tl.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tr.values = true := by
  decide +kernel
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 9729917487
noncomputable def c2407tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33d0ccf4f33dfc0f4303d3c0f4033dfc0c4f33c000c7f00000000f0003c0f00331
noncomputable def c2407tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccf0f33cfccffc33c30cf3c33c0ccfff3cff0f3033cc3cf2fc0c830f2fc0cc00cf
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2407t⟩
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tl.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tr.values = true := by
  decide +kernel
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 8961917527
noncomputable def c2408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccf23fc8c3d00c433130c8ffcf3f03fcf0f0000f0003c033f3ffc
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2408t⟩
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  decide +kernel
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 8961917547
noncomputable def c2409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fc80cf30c8cfd3ff4cf20cc7ffc00c7c3c0003c00f3f0c3d
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2409t⟩
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  decide +kernel
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 8965117567
noncomputable def c2410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce033cc3d30c8cf2f0f00310003c00c0f0331
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2410t⟩
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  decide +kernel
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 8981117567
noncomputable def c2411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3c3c0cf0f3cfc03cc00003c000c00c3c
noncomputable def c2411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccf20338cce30c8f320cc4c3d3cf40f2
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2411t⟩
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tl.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tr.values = true := by
  decide +kernel
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 8990717567
noncomputable def c2412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccce0c3cf323cf4c3233c8331fcf0031f300000f003f00f0f0c3d
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2412t⟩
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  decide +kernel
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 8997117567
noncomputable def c2413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3233c8cfe00c43310003c00f0f0c3d
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2413t⟩
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  decide +kernel
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 9003517567
noncomputable def c2414tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0009e74b14800279d000027a8a0629bd2746cc00000008a04000526a2818a6e27d1b3229b80026bc016e27d1b322938000100000000004000538000100016e0009af005bd2746cc
noncomputable def c2414tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ce93baa016200092d8002804fbaa2c520000e29314800038a000afa4eea8b14d2749c54c5349d271531489f49c5000a27d2714b1489f49c5000b49d2714002800038a
noncomputable def c2414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311172994973) c2414tll c2414tlr
noncomputable def c2414trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c520136378002be8d8de000a0136378b14ce93bd24c533a4ef48b14804d8de2c52fa4ef48b14804fbd24c52013ef48058d2744b6016227d12da29889f44b68a6349d12d9314be93bd2
noncomputable def c2414trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x58ce93a278a633a4e89c058be93a270162013e89e298804fa278a62fa4e89c000004f5170000fa4d45cb14ce8d8de4c52fa36378002ce8d8de4c533a363780004e93517
noncomputable def c2414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761482762462) c2414trl c2414trr
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377398625462) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x149d04fa4e937d26013c0010000), (unpackWindows 6 3 5 0x229880b14c5258a40028000), c2414t⟩
theorem c2414tll_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414tll.values = true := by
  decide +kernel
theorem c2414tlr_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414tlr.values = true := by
  decide +kernel
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311172994973) c2414tll c2414tlr (by decide +kernel) c2414tll_closed c2414tlr_closed
theorem c2414trl_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414trl.values = true := by
  decide +kernel
theorem c2414trr_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414trr.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761482762462) c2414trl c2414trr (by decide +kernel) c2414trl_closed c2414trr_closed
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377398625462) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 9006717567
noncomputable def c2415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f033cc3233c8cfe00c43310003c00f0f0c3d
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2415t⟩
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  decide +kernel
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 9013117567
noncomputable def c2416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c2416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33f83fe3ff83f230f4c3233c8ff2
noncomputable def c2416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2416tl c2416tr
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2416t⟩
theorem c2416tl_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tl.values = true := by
  decide +kernel
theorem c2416tr_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tr.values = true := by
  decide +kernel
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2416tl c2416tr (by decide +kernel) c2416tl_closed c2416tr_closed
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 9019517567
noncomputable def c2417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313ff3ffc00c4cfc0003c00f0f3cfc
noncomputable def c2417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3fe3ff8ff230c8cf20fc8cfe
noncomputable def c2417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2417tl c2417tr
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2417t⟩
theorem c2417tl_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tl.values = true := by
  decide +kernel
theorem c2417tr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tr.values = true := by
  decide +kernel
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2417tl c2417tr (by decide +kernel) c2417tl_closed c2417tr_closed
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 9022717567
noncomputable def c2418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3ff80cf3fc8c3233c8cfe0cc7ffc00c7c3c0003c00f3f0c3d
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2418t⟩
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418t.values = true := by
  decide +kernel
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 9473917587
noncomputable def c2419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331f0f3f3c00c4cc00003c00fc03cc0
noncomputable def c2419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33c80c3033c3320cf4f3d30c8f32
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2419t⟩
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tl.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tr.values = true := by
  decide +kernel
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 10113917587
noncomputable def c2420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc4ffc33f3cfcfff3fc0f0f3f000003c00f303f3c
noncomputable def c2420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf03cc0cf333ccf20fc8c320cf4f3d3cc8ff2
noncomputable def c2420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2420tl c2420tr
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2420t⟩
theorem c2420tl_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tl.values = true := by
  decide +kernel
theorem c2420tr_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tr.values = true := by
  decide +kernel
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2420tl c2420tr (by decide +kernel) c2420tl_closed c2420tr_closed
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
