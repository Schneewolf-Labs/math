import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part163
noncomputable def c1910M : Machine 4 := unpackMachine4 10294348877
noncomputable def c1910tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30ccc0f303f000c00f033c0ff0
noncomputable def c1910tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc8ffdf0c8cfd0fc4c3d3cf43fd
noncomputable def c1910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1910tll c1910tlr
noncomputable def c1910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fffe333f3fef3f83fe3ffb0fefcf80fe0cfbff2c0fbc3eccf8cfe
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1910t⟩
theorem c1910tll_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tll.values = true := by
  decide +kernel
theorem c1910tlr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tlr.values = true := by
  decide +kernel
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1910tll c1910tlr (by decide +kernel) c1910tll_closed c1910tlr_closed
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tr.values = true := by
  decide +kernel
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 10294348937
noncomputable def c1911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff43f130f4f3d3330fcc00c00f00c300f1
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fcfefff8ccff0f833efccbcf2ffcbf3e
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1911t⟩
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 10294348977
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d3cf4cfd3f300f100c00f033303f1
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fcfefff8ccff0f833efccbcf2ffcbf3e
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 10294349037
noncomputable def c1913tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c1913tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f10fc4ffc03f0cfcf3f3ffc
noncomputable def c1913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1913tll c1913tlr
noncomputable def c1913trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3efccbcf2ffcbffd33f7cfd3ff7c32
noncomputable def c1913trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffe3cfbf3ef3f8ccf
noncomputable def c1913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1913trl c1913trr
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1913t⟩
theorem c1913tll_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tll.values = true := by
  decide +kernel
theorem c1913tlr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tlr.values = true := by
  decide +kernel
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1913tll c1913tlr (by decide +kernel) c1913tll_closed c1913tlr_closed
theorem c1913trl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913trl.values = true := by
  decide +kernel
theorem c1913trr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913trr.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1913trl c1913trr (by decide +kernel) c1913trl_closed c1913trr_closed
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 10294349057
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdfcf4cfdf0f43f130f4f3dfff3cfc3ff00fc00c00f033f00f1
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffffbf3ef3f8ccf0cfbff2f0fbf32fff7c32f3c8f3e
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 10294349077
noncomputable def c1915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d3cf4cfd3ff00f100c00f033f03f1
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fcfefff8ccff0f833efccbcf2ffcbf3e
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1915t⟩
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tl.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 10294349097
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2fccbcf23ff4f3d33f7c320fc4ffc03c40fc00c00f033f0c3d
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3fc0f3c3cccffffbf3ef3f833e30fbc3e3cf8c0f
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 10294349137
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d33f40f10fc4c3d33f03fc00c00f00fc0ffc
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff3ef3fbffeffcbc3ef0cbf32f3c833e
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 10294349157
noncomputable def c1918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd30f4f3d33f4ffc03c4cfc00c00f00ff03f1
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcff3f8ffefff833efcfbff2fccbcf2f0f8cfe
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1918t⟩
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 10294349177
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff43f130f4f3d33f0ffc00c00f00fc00f1
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcfe0ffbffef0f833efccbcf2ffcbf3e
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 10297548817
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcf2ffc833e3cf7c3200c00f130f7f32
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 10684748817
noncomputable def c1921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0cfbcf2ffc83c3fcc8f3df0c80f100c033030f40f2
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1921t⟩
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  decide +kernel
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 11324748817
noncomputable def c1922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cbcf23ff7c32fcc8c3d3cf40f100c03f00fc4cfd
noncomputable def c1922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3ffbffe0fcccfef3f833effcbc3efcf83fe
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1922t⟩
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tl.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tr.values = true := by
  decide +kernel
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 10687948817
noncomputable def c1923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c33ef3cbff2030cf3df0c80f100c033030f7f32
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1923t⟩
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  decide +kernel
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 11327948817
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8cfd3ff7c320fc4c3d00c03f003c4f3d
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff80f3333ff3effcbc3e0cfbcfe
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 11587148817
noncomputable def c1925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c003f3cbff20c3cf3df0c80f100c033030f7f32
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1925t⟩
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  decide +kernel
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 11651148817
noncomputable def c1926tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12a9dccab1ad6ae632ac40091dccab104aae632ac6b5ab18cab10024e632ac655ab98cab104aac632ac6b5a800089d0024c632ac4002800058d000000006000000003281456a000227655ab18cab1
noncomputable def c1926tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800772f0000c63248c000398c9230000773100c0558000382ad620000e0800000ee617956a001eae6b5a80eeab1022a001eae412a80eeab1ad6a7732ac400400eeab1956a03baac6b5a8007ab9
noncomputable def c1926tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2566945295025) c1926tll c1926tlr
noncomputable def c1926trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12ab98c6570024e63195c08ab98c657ad6ac63195d15ab18c657956ac63195c004398c657022ac63195c004318c6570024c63195c000318c94b956a001dd1eb5a80077470000e63252c12ab18c657
noncomputable def c1926trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x956a03b995eb5a80ee65704aa03b995eb5a9dcc657022a03b995d15a80ee657456a773195c08a9dcc65704aa773195c0041dcc657956ae63195eb5ab98c6570024773195e55a9dcc657
noncomputable def c1926tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192584857175) c1926trl c1926trr
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192524543815) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x771dcc7318c6300038000), (unpackWindows 9 3 5 0x56b5956a8ad412a8115002400200028000), c1926t⟩
theorem c1926tll_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tll.values = true := by
  decide +kernel
theorem c1926tlr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tlr.values = true := by
  decide +kernel
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2566945295025) c1926tll c1926tlr (by decide +kernel) c1926tll_closed c1926tlr_closed
theorem c1926trl_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926trl.values = true := by
  decide +kernel
theorem c1926trr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926trr.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192584857175) c1926trl c1926trr (by decide +kernel) c1926trl_closed c1926trr_closed
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192524543815) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 11718348817
noncomputable def c1927tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14865ccbb89ae07766ee26b831ccbb80520c732ee26b865ccbb80520001eee26b81dccbb8000000006026b800001809ae0001eee01481dccbb8
noncomputable def c1927tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x173580f79c1a4d603de7066b9800058d5cd6000e70693580039c105219766ee000000032819ae0c766ee014831d9bb89ae19766ee0002800058d
noncomputable def c1927tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88078130104) c1927tlll c1927tllr
noncomputable def c1927tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1499dcc5dd9ae6c7317766b980075dd0526001d7766b99dcc5dd5cd6ecde706935bb379c15cd6e65e706935b9979c10028e65e70400a3b379c1
noncomputable def c1927tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x173580003825cd6000207a6b9e5d95dd052797657740558000382052677657766b9b1d95dd9ae79731774149e5cc5dd9ae67765774149b1d95dd
noncomputable def c1927tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88501700061) c1927tlrl c1927tlrr
noncomputable def c1927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2685368769) c1927tll c1927tlr
noncomputable def c1927trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x173580ee866a4d603ba199735bb2ecb2a4d6ecbb2c800a3b2ecb25cd6e63b2ca935b98ecb2001003bb2c973580eecb2a4d603bb2c800a398ecb2
noncomputable def c1927trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800772f9ae6001dcbc0001dcc403000003b985c0001dd9a235cd6ecba19a935bb2e8665cd6e63a19a935b98e8660028e63a19800a3b2e866
noncomputable def c1927trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2685331558) c1927trll c1927trlr
noncomputable def c1927trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26b9e5d972f05279765cbc1499dd972f9ae6c765cbc149b1d972f9ae79731cbc149e5cc72f05267731cbe6b9b1cc72f0526c731cbe6b99dd972f
noncomputable def c1927trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31d9a530001976694c00a3b2e64f0000c73294c00065cca530028e63993d735bb2e64fa4d603b993d735b98e64fa4d6e63993e935bb2e64f
noncomputable def c1927trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594910238287) c1927trrl c1927trrr
noncomputable def c1927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661166139183) c1927trl c1927trr
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2831859845150) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x197658ec9dd9765ce63807765cc639877300038000), (unpackWindows 7 3 5 0x50149cd73a4d6b9ac0028000), c1927t⟩
theorem c1927tlll_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlll.values = true := by
  decide +kernel
theorem c1927tllr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tllr.values = true := by
  decide +kernel
theorem c1927tll_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88078130104) c1927tlll c1927tllr (by decide +kernel) c1927tlll_closed c1927tllr_closed
theorem c1927tlrl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlrl.values = true := by
  decide +kernel
theorem c1927tlrr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlrr.values = true := by
  decide +kernel
theorem c1927tlr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88501700061) c1927tlrl c1927tlrr (by decide +kernel) c1927tlrl_closed c1927tlrr_closed
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2685368769) c1927tll c1927tlr (by decide +kernel) c1927tll_closed c1927tlr_closed
theorem c1927trll_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trll.values = true := by
  decide +kernel
theorem c1927trlr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trlr.values = true := by
  decide +kernel
theorem c1927trl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2685331558) c1927trll c1927trlr (by decide +kernel) c1927trll_closed c1927trlr_closed
theorem c1927trrl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trrl.values = true := by
  decide +kernel
theorem c1927trrr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trrr.values = true := by
  decide +kernel
theorem c1927trr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594910238287) c1927trrl c1927trrr (by decide +kernel) c1927trrl_closed c1927trrr_closed
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661166139183) c1927trl c1927trr (by decide +kernel) c1927trl_closed c1927trr_closed
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2831859845150) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 11734348817
noncomputable def c1928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc8f3d00c00f130f4032
noncomputable def c1928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c003ffc800e0c380c3
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1928t⟩
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tl.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tr.values = true := by
  decide +kernel
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 11907148817
noncomputable def c1929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfffc80030c3fc32fcc8c3d00c00f13cf7cf2
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1929t⟩
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  decide +kernel
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 11971148817
noncomputable def c1930tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb3ab18cab19d6ac632ac40029dcc9a1000ac632684002b98c9a10166c632ac4002800058d9d6a000227400031882810000000060000000032810000e620a06b5a800089d
noncomputable def c1930tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b5a80eeab12cea001eae4b3a80eeab1ad6a7732ac405980eeab19d6a03baac40599dccab12cea7732ac675ab98cab10166e632ac4b3ab98cab1ad6ae632ac675a9dccab1
noncomputable def c1930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979282864817) c1930tll c1930tlr
noncomputable def c1930trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b98c64f0166c63195eb5a8007747000a001dcbe75a8007747000ac63193c0001dcc4030000c63185eb588000382ad6a001eae405580003820000c63100c00000ee617
noncomputable def c1930trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x275a80ee657ad6a03b995eb5a9dcc6572cea773195e75a9dcc6572cea03b995e75ab98c657ad6ae63195c059b98c6579d6ac63195eb5ab18c6572ceae63195c0599dcc657
noncomputable def c1930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771669673559) c1930trl c1930trr
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704353032889) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x771dcc7318c6300038000), (unpackWindows 6 3 5 0x2b5aceb52cea02cc0028000), c1930t⟩
theorem c1930tll_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tll.values = true := by
  decide +kernel
theorem c1930tlr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tlr.values = true := by
  decide +kernel
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979282864817) c1930tll c1930tlr (by decide +kernel) c1930tll_closed c1930tlr_closed
theorem c1930trl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930trl.values = true := by
  decide +kernel
theorem c1930trr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930trr.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771669673559) c1930trl c1930trr (by decide +kernel) c1930trl_closed c1930trr_closed
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704353032889) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 12035148817
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf000fcf2ffc80c30cc8032f0c8c3d00c00f13cf7f32
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 12230348817
noncomputable def c1932tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aba800058d0000000ca04002800058d0012e83b3001760007cc00012783b300004ee0ecc005d8edc32e017641d0cb805d87dc32e000480f0cb800000000602ab9000018005d803c32e01766f70cb8
noncomputable def c1932tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f55800091e01560000e09755800038205eaedc179417ac1d05e505ea7dc179417aef705e505ea001d79400bee19ab1bd56000eb2400b9e19ab100007866e9400b80f9ab1002ee866ac417a80f05e5
noncomputable def c1932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69049253) c1932tll c1932tlr
noncomputable def c1932trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf07170000783920c00041d0483002fb83999800b9e0e666002ee83999800b80f0666bd56edef70af55c1dbdc2bd567def70af55ee0edc2bd56783b70af55ba0edc2bd5603ef70af55ef7bdc2
noncomputable def c1932trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe83a17c0006e0e85f002eedc1d5c00bc1d0757002e7dc1d5c00bef7075705ebbdee0bc17a9f7b82f05eaedee0bc17a80fb82faaea001e0bc17a9e0e82f05eb076e0bef5580f0757
noncomputable def c1932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671119407) c1932trl c1932trr
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3252766670274) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1bdeddbd9f7b83b603ef7b83b703ee107400786e0e741c78380038000), (unpackWindows 6 3 5 0xb82f5aaeb7aac0028000), c1932t⟩
theorem c1932tll_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tll.values = true := by
  decide +kernel
theorem c1932tlr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlr.values = true := by
  decide +kernel
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69049253) c1932tll c1932tlr (by decide +kernel) c1932tll_closed c1932tlr_closed
theorem c1932trl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trl.values = true := by
  decide +kernel
theorem c1932trr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trr.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671119407) c1932trl c1932trr (by decide +kernel) c1932trl_closed c1932trr_closed
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3252766670274) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 12291148817
noncomputable def c1933tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x135ab98cab1ad6ae632ac535ab18cab1ad6ac632ac409ab98cab14d6a0002276b5a800089d000000006000000003281000a000163409ab18cab1
noncomputable def c1933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x558000382ad620000e0ab5a8007ab90012c632b24004b98cac94d6a03baac6b5a80eeab14d6a7732ac6b5a9dccab1001203baac409a8007ab9
noncomputable def c1933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41504524977) c1933tll c1933tlr
noncomputable def c1933trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x135ab18c657ad6ac63195eb5a80077470012c63195c09ab18c6570000e63249c002800772f0000c64920c00000ee6170000c63249d35a8007747
noncomputable def c1933trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad6a03b995eb5a9dcc657026a03b995d35a80ee6570012773195c09a9dcc657026ae63195d35ab98c657ad6ae63195d35a9dcc657
noncomputable def c1933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1268303447) c1933trl c1933trr
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31245443) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x771dcc7318c6300038000), (unpackWindows 6 3 5 0x2b5aa6b5026a00240028000), c1933t⟩
theorem c1933tll_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tll.values = true := by
  decide +kernel
theorem c1933tlr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tlr.values = true := by
  decide +kernel
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41504524977) c1933tll c1933tlr (by decide +kernel) c1933tll_closed c1933tlr_closed
theorem c1933trl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trl.values = true := by
  decide +kernel
theorem c1933trr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trr.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1268303447) c1933trl c1933trr (by decide +kernel) c1933trl_closed c1933trr_closed
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31245443) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 12550348817
noncomputable def c1934tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800058d000ae625634ab95eeeab00000000ca0400031232812ae4e63aac0ab91eeeab00000000060000039891802ae403baac0ab932eeab0
noncomputable def c1934tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55b1cc92601577732498ab8deee5d501560000e080559dcc9262ae2e639754ab89eee5d50156c756324055ddd58c92ae203b9754ab8b2ee5d5
noncomputable def c1934tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22982514889) c1934tll c1934tlr
noncomputable def c1934trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31cc483000003b985d715b2f7bba5c577bdeee80001dcc4835c5603deee9715b997bba5c567732ee9715b1ccbba5c577732ee97159ef7bba
noncomputable def c1934trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1577bb991cab8def772f01567bb991c055b2ee6472ae2e65dcbcab89ef772f000a001dcbc002ddcc72f2ae203ddcbcab8b2f772f
noncomputable def c1934tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60352023) c1934trl c1934trr
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586319358906) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xbdeecbdcf7bb99701ef7bb99771eee731c03baee631cc3b98e6240038000), (unpackWindows 4 3 5 0x2ae202ac0028000), c1934t⟩
theorem c1934tll_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tll.values = true := by
  decide +kernel
theorem c1934tlr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tlr.values = true := by
  decide +kernel
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22982514889) c1934tll c1934tlr (by decide +kernel) c1934tll_closed c1934tlr_closed
theorem c1934trl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934trl.values = true := by
  decide +kernel
theorem c1934trr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934trr.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60352023) c1934trl c1934trr (by decide +kernel) c1934trl_closed c1934trr_closed
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586319358906) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 12569548817
noncomputable def c1935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8cfd3ff7c320fc4c3d00c00f003c4f3d
noncomputable def c1935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc30f333fcceffcbc0efc3bfce
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1935t⟩
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tl.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tr.values = true := by
  decide +kernel
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 12572748817
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3c803233f4ffdf0c83f130f43f000c00f003c4f3d
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf00cc0f30c3ff0ef33bc0e0038c0e3c3bfce
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 12575948817
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8cfd3ff7c320fc4c3d00c00f003c4f3d
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cc0f0c3cf0fff38033f03bf0ef33800f
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 12585548817
noncomputable def c1938tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf10fc7f3100c00f0f0c40f1
noncomputable def c1938tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ffdfff4cfdf0f4f3dfcf7cfd
noncomputable def c1938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1938tll c1938tlr
noncomputable def c1938trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffe00cff3ef3cbff2f0fbcfe
noncomputable def c1938trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c1938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1938trl c1938trr
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1938t⟩
theorem c1938tll_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tll.values = true := by
  decide +kernel
theorem c1938tlr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tlr.values = true := by
  decide +kernel
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1938tll c1938tlr (by decide +kernel) c1938tll_closed c1938tlr_closed
theorem c1938trl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938trl.values = true := by
  decide +kernel
theorem c1938trr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938trr.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1938trl c1938trr (by decide +kernel) c1938trl_closed c1938trr_closed
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 12588748817
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff2f0fbf323ff7c32f3c8c3d3cf40f100c00f00fc4cfd
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3c3ff0ff33cc0ff03c033f3fbffe003c30f
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 12601548817
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8cfd3ff7c320fc4c3d00c00f003c4f3d
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc30f333fcfeffcbc3efcfbffe
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 12604748817
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbc3233f4ffdfcc83f130f43f000c00f003c4f3d
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf00cc3f30c3c3fe3ff8cfef0fbf3ef3fbffe
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 12607948817
noncomputable def c1942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8cfd3ff7c320fc4c3d00c00f003c4f3d
noncomputable def c1942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc30f333fcfeffcbc3efcfbffe
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1942t⟩
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tl.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tr.values = true := by
  decide +kernel
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 12611148817
noncomputable def c1943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfffc80330c3fc32fcc8c3d00c00f13cf7cf2
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1943t⟩
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  decide +kernel
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 12675148817
noncomputable def c1944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf00cc3f2ffc83f303cbc32fcc8c3d00c00f13cf7cf2
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1944t⟩
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  decide +kernel
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 14595148897
noncomputable def c1945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc32c00c0ff03c4c3d00c0c0cf030c32
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1945t⟩
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  decide +kernel
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 14083148937
noncomputable def c1946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3df0cbc0c00c000c30300f1
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1946t⟩
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  decide +kernel
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 14111948977
noncomputable def c1947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc32303803f03c4c3d00c0c30f0300fd
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1947t⟩
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  decide +kernel
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 14095949137
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28019edc4ba20001b9005481bddb82d540037b10a97000dec4016e000327005a81bdda80000000060000067b318000000cf6652aa880006b4
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb55000d8f72a5c00663dc054833d74e016a06f55b80028007ba7000adeeea94002b7bbad50001d98ca04002800048d000b9ecd2340548000382
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x19e81bd00339ecc0068000), (unpackWindows 6 3 5 0x5a952e2d5402a40028000), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 14127949137
noncomputable def c1949tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28017dd44b5e0001770a96800bdbc015205ef2d0054ed7bcb42a5abdaf6f000002fb894016a0002e700005f711800000000060000066711800001bcce250002af799a4
noncomputable def c1949tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa96af797cf2a5a005dfbc05482fb6c601520000e08054ef336c6000a001ea9c002800048d000b99c52340004e232814b5fb5ed79000000032810001b88ca04002df7148d
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1294799975908) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xbef6bd817b5ef2005f799df71cce2bdac0058000), (unpackWindows 4 3 5 0x2a5a02a40028000), c1949t⟩
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tl.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tr.values = true := by
  decide +kernel
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1294799975908) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 14111949177
noncomputable def c1950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc32333833f03c4c3d00c0cf0f0f03fd
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1950t⟩
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  decide +kernel
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 16662348977
noncomputable def c1951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc00ef038c3d00c0c0c03c7c32
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1951t⟩
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  decide +kernel
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 16662349177
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffcce33fff0ef3cbc0e033bc3230f4f3d3cf00300cc0c3c03c7f32
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 17052748817
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf200cbc32fcc8c3d00c033003c4f3d
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0c333fff0e303bc0e3c3bcce
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 17692748817
noncomputable def c1954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc8cfd3ff40320fc4c3d00c03f003c4f3d
noncomputable def c1954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffcceff380f3f038f0effc800e303bf0e
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1954t⟩
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  decide +kernel
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 16694348977
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d3cf4cfd3f300f100c00f033303f1
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffcfefff8cfff0f833efccbcf2ffcbf3e
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 16694349177
noncomputable def c1956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ffbffef0f8ffdf0cbcfe30f40f10fc4cfc00c03f03ff0cfd
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1956t⟩
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  decide +kernel
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 17084748817
noncomputable def c1957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbf32f3c83f230f4f3d00c033003c7c32
noncomputable def c1957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffff83c333fc3fefcf8cfef3f8ffe
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1957t⟩
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tl.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tr.values = true := by
  decide +kernel
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 17724748817
noncomputable def c1958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfd3ff43f100c03f003c4c3d
noncomputable def c1958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffe0fcc3fef0f8cfef3f8ffe
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1958t⟩
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tl.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tr.values = true := by
  decide +kernel
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 18307148877
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cbf3203cbc323cf7032ccc80f13c33f0cf0300300cc0c0c0c30c3d
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fff0fc3f33fc3c3330fcc3f00c3f2cfcbff2fc0cfc3
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 18307148937
noncomputable def c1960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc32f00fc3ff0300f100c000c3030c3d
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1960t⟩
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  decide +kernel
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 18307148997
noncomputable def c1961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff00fcc03f00cc3ff0c80f130f4c0c00c000cf030003
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1961t⟩
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  decide +kernel
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 18307149197
noncomputable def c1962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03fcc3df0cbc3c00c0c3c03c7c03
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1962t⟩
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  decide +kernel
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 18947148937
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f4f3dff33ccc3f300f1fc3030c3c30c0c00c000cf030ccc
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3fff33f3cfff2fccbcf2f0cfff3
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 18947148957
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c320cf4f3dfcf40f100c0cccf330c3d
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3cbc33f0ffcff
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 18947149197
noncomputable def c1965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffcc3df0cbcfc00c0cfc03c7c33
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1965t⟩
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  decide +kernel
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 20483148837
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3df0c83cc00c000c03300f1
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 20502348877
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff033bcf2ffc83cef0c8c3d3cf43cc00c033003c7f32
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 20495948897
noncomputable def c1968t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0c3fcf0ce0cff4f032f00fc00f103fc403f0000c0f0f000f30303d
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1968t⟩
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968t.values = true := by
  decide +kernel
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 20527948897
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fffc0fc00ff3c3f833fd3c0cbc03f03fc403cc003c403f0000c0f0f03c330303d
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 20483148937
noncomputable def c1970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccbcf2ffc8c3d3cf43cc00c033003c7c32
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1970t⟩
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  decide +kernel
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 20547148977
noncomputable def c1971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0c333ffcf20ccbf32ffc803230f4f3d0f30030003030c03c7c32
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1971t⟩
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  decide +kernel
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 20867148977
noncomputable def c1972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c80c3f0c8c3d3cf43cc00c033003c4332
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1972t⟩
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  decide +kernel
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 20995148977
noncomputable def c1973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffff2fccbcf2030cf3df0c80f100c03cc30f4332
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1973t⟩
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  decide +kernel
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 21059148977
noncomputable def c1974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff030ccff000fcf2ffc83030cc8f3df0c80f100c03cc30f7f32
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1974t⟩
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  decide +kernel
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 21251148977
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffff2fccbcf203ccf3df0c80f100c03cc30f4332
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 21379148977
noncomputable def c1976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fc0f3f3cbff230fc3323cf7c3203c403003303cc30f7f32
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1976t⟩
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  decide +kernel
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 21635148977
noncomputable def c1977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccffffcbcf20fc80f30cc8f3df0c80f100c03cc30f7f32
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1977t⟩
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  decide +kernel
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 21699148977
noncomputable def c1978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff03cfcf2ffc83f30cc8f3df0c80f100c03cc30f7f32
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1978t⟩
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  decide +kernel
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 20867148997
noncomputable def c1979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3cbff20c0cf3df0c80f100c03cc30f7f32
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1979t⟩
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  decide +kernel
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 20995148997
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff030ccffffcbf32f3c8303f0c8f3d00c80f100c03cc30f4332
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 21059148997
noncomputable def c1981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc003f3cbff20c0cf3df0c80f100c03cc30f7f32
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1981t⟩
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  decide +kernel
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 21571148997
noncomputable def c1982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3cbff20cccf3df0c80f100c03cc30f7f32
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1982t⟩
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  decide +kernel
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 21635148997
noncomputable def c1983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccffffcbcf20fc8333fcc8f3df0c80f100c03cc30f40f2
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1983t⟩
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  decide +kernel
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 21699148997
noncomputable def c1984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff03cfff20ccc3f3fcc8f3df0c80f100c03cc30f7cf2
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1984t⟩
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  decide +kernel
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 20495949077
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc32333b03f03c4c3d00c0cf00ff03fd
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 20483149097
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c8cff03c40300ff0c3d
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 20495949137
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff400f103fc4303d03fc0fff0000c0f0f03cfc003fc
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffff03fc30fff0ffcffce3c0c8f0ce3cf3bc03f
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 20527949137
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc40ffc0fff0fffc00ff033fc000c00ff03c3f0f3fc
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ffffffff03f0c3fff0ff3c3f8f3fe0cff43ffd3c0c8fffe
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 20495949157
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03f0c3fc33fd3c0c8f0ce003c40ff1000c0f0f000ff0303d
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 20527949157
noncomputable def c1990t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03f0c3fc33fd3c0c8f0fe003c40ff1000c0f0fc00ff0303d
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1990t⟩
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990t.values = true := by
  decide +kernel
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 20547149177
noncomputable def c1991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f20f0c0f100c00fc0ff0c3d
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1991t⟩
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  decide +kernel
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 20867149177
noncomputable def c1992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbcf20fc83c3f0c8c3d3cf43fc00c033003c7f32
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1992t⟩
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  decide +kernel
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 20995149177
noncomputable def c1993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f0ccffffcbcf20fc80c30cc8f3df0c80f100c03fc30f7f32
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1993t⟩
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  decide +kernel
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 21059149177
noncomputable def c1994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f0ccff000c3f2ffc8303fcc8f3df0c80f100c03fc30f7cf2
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1994t⟩
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  decide +kernel
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 21379149177
noncomputable def c1995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc83f333fcc3d00c03fc03c7c32
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1995t⟩
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  decide +kernel
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 21635149177
noncomputable def c1996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f20fccc3d00c03fc03c7c32
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1996t⟩
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  decide +kernel
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 21699149177
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f20fccc3d00c03fc03c7c32
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 20547149197
noncomputable def c1998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc320f0c0f100c00fc0ff0c3d
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1998t⟩
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  decide +kernel
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 20867149197
noncomputable def c1999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffff2fccbcf20f0cc3d3cf43fc00c033003c7c32
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1999t⟩
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  decide +kernel
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 20995149197
noncomputable def c2000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff030fcf2ffc83c30cc8f3df0c80f100c03fc30f7f32
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2000t⟩
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  decide +kernel
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 21059149197
noncomputable def c2001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0c0fff2000c3c3fcc8f3df0c80f100c03fc30f7cf2
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2001t⟩
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  decide +kernel
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 21379149197
noncomputable def c2002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fcc3d00c03fc03c7c32
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2002t⟩
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  decide +kernel
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 21635149197
noncomputable def c2003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f20fccc3d00c03fc03c7c32
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2003t⟩
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  decide +kernel
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 21699149197
noncomputable def c2004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0c83f303c40300ff0c3d
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2004t⟩
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  decide +kernel
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 21766348977
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f43f130f7c3d03c4cf100c3030c033cf1
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcce03fccfff0cbc0e3ff7ffd30c8cce
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 21766349177
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffd0ff4ffdf0f43f130f4cfd33c73fc03c703c00c3030c3f3cf1
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fffce33fc3fff33bc0e3338ff233cbcf2ffc8fce
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 22796748817
noncomputable def c2007tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc4cff1c03c7f3f0003c40ff1ccfc3c3f00cfc303f0000c003f030fc0f3f0
noncomputable def c2007tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcff40ffdccff7c3fd0cff4f3fdc0ff4303d00ff4fff10ffc73ff1fffc4c3fd
noncomputable def c2007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c2007tll c2007tlr
noncomputable def c2007trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033bc0ce30038f032c003bc00e000c8fffdffff43ffd33ff7cffdcfff70032
noncomputable def c2007trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3fcc0f3003cf00f3f03cf33ce3cf3bf0cecc338f0ce0cf3bf3ce
noncomputable def c2007tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2007trl c2007trr
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2007t⟩
theorem c2007tll_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007tll.values = true := by
  decide +kernel
theorem c2007tlr_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007tlr.values = true := by
  decide +kernel
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c2007tll c2007tlr (by decide +kernel) c2007tll_closed c2007tlr_closed
theorem c2007trl_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007trl.values = true := by
  decide +kernel
theorem c2007trr_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007trr.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2007trl c2007trr (by decide +kernel) c2007trl_closed c2007trr_closed
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 21775948817
noncomputable def c2008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc0fccff333bffdf0cbcce0ff4c3df0f4cf100c00f1f3c4ffd
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2008t⟩
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  decide +kernel
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 22172748817
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c83fd00c8c3d00c033003c4f3d
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0c333fcccef3cbff20c38fce
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 22812748817
noncomputable def c2010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3c80320ff4ffdf0c8c3d3cf40f100c03f00fc4cfd
noncomputable def c2010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffffcef338fce03ccf0efc3bc0e0038c0e0c38cce
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2010t⟩
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  decide +kernel
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 21871948817
noncomputable def c2011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfd33c7cf100c303003c4c3d
noncomputable def c2011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff00fc3f33fccfefff7c32f0fbcfe
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2011t⟩
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  decide +kernel
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 22511948817
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff4c3d00c3c3003c4cfd
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfef0cbc3e33fbc33
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 22204748817
noncomputable def c2013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc83fdf0c8c3d00c033003c4f3d
noncomputable def c2013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3c333fc3fe0fcbff233f8ffe
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2013t⟩
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tl.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tr.values = true := by
  decide +kernel
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 22844748817
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f43fd3ff43f100c03f003c4c3d
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffe0fcc3fef0f8cfef3f8ffe
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 23046348837
noncomputable def c2015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc320f380f100c000c0330c3d
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2015t⟩
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  decide +kernel
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 23046348877
noncomputable def c2016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc00e0f38c3d00c00cc03c7c32
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2016t⟩
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  decide +kernel
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 23046348937
noncomputable def c2017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c83ce3cf40f130f40cc00c03300f33c32
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2017t⟩
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  decide +kernel
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 23046348957
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3103c433100c00ccc330f31
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffce33fc3ce30f7c3df0c8fce
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 23046349037
noncomputable def c2019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130f40f1c3c4cf130f00fc00c3030f0c30fc
noncomputable def c2019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcfceff38cfff0383ce33f7cfdf0cb3ce
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2019t⟩
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tl.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tr.values = true := by
  decide +kernel
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 23046349057
noncomputable def c2020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0c83ce03c403003f0c3d
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2020t⟩
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  decide +kernel
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 23046349077
noncomputable def c2021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dc3c4cf1f3c70fc00c303003f00f1
noncomputable def c2021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffce33ff3cef0c8c0e0f38fce
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2021t⟩
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tl.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tr.values = true := by
  decide +kernel
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 23046349137
noncomputable def c2022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf103c4cf10ff00fcc3f33fcffc03f03fc0cf000c3030f3c303c
noncomputable def c2022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff38cff0f38ccef338fcef0c8ffdfff4cfd30f7c3d0ff7c0e
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2022t⟩
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  decide +kernel
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 23046349157
noncomputable def c2023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7cf10fc4ff1c3f00f100c303003f0cf1
noncomputable def c2023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcfceff38cfff0cbc0ef0f4cfdf3f43ce
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2023t⟩
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  decide +kernel
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 23049548817
noncomputable def c2024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70f130f7c3100c303130c40f1
noncomputable def c2024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffce33ff3cef0c8c0e0f38fce
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2024t⟩
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  decide +kernel
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 23436748817
noncomputable def c2025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbc320ccbf3230f4f3d00c033003c4032
noncomputable def c2025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0c30f0ccff0c380ce0fcbff200383ce
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2025t⟩
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  decide +kernel
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 24076748817
noncomputable def c2026tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc400f1c03c40ff1f0fc0f3f0000c003f0c0fc3f3f0
noncomputable def c2026tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff43ffdcfff4fffd0cff733fd3ffc7fff10c0f7f3fd
noncomputable def c2026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c2026tll c2026tlr
noncomputable def c2026trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33b00cef0338f0cec003bc00ec00c8f0320003800ce
noncomputable def c2026trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ffc03cfc0f30c3fff3cec0f3bc3ce3cf3800f3
noncomputable def c2026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c2026trl c2026trr
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2026t⟩
theorem c2026tll_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tll.values = true := by
  decide +kernel
theorem c2026tlr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tlr.values = true := by
  decide +kernel
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c2026tll c2026tlr (by decide +kernel) c2026tll_closed c2026tlr_closed
theorem c2026trl_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026trl.values = true := by
  decide +kernel
theorem c2026trr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026trr.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c2026trl c2026trr (by decide +kernel) c2026trl_closed c2026trr_closed
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 23439948817
noncomputable def c2027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3c3ffc83ce03ffcf2f0cbf3230f40300cc00f13cf43f2
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2027t⟩
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  decide +kernel
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 24079948817
noncomputable def c2028tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f130f43f000c0cf0f3c00f1
noncomputable def c2028tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc83f23fc8cf23ff7ffdf0cbcf2
noncomputable def c2028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2028tll c2028tlr
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fff03fc0cc3f33f38ccef3383ceff380ff
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2028t⟩
theorem c2028tll_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tll.values = true := by
  decide +kernel
theorem c2028tlr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tlr.values = true := by
  decide +kernel
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2028tll c2028tlr (by decide +kernel) c2028tll_closed c2028tlr_closed
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 23062348817
noncomputable def c2029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3cbff20f38f3df0c80f100c033030f7f32
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2029t⟩
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  decide +kernel
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 23449548817
noncomputable def c2030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cbc32fccbcfd3cf7f3dfff7c3d3fc4c3d03c40300cc033133c433d
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fffce0f0fcff0f3bf0ef33bff20fc8ff2f038fce
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2030t⟩
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 24089548817
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff7cfd3ff7f3d0cf4f3d33f4c3d0fc4ff103c40300fc033133c7c3d
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccffff383f3f3fc3cef03bcce3fc8cf2f3c83f2ffc8fce
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 23452748817
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f3bcf2ffc80c30cc8f3df0c80f100c033030f7f32
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 24092748817
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccbf323ff4032f0c8c3d3cf40f100c03f00fc4cfd
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0f3bfce03ccf0efc38c0effc800ef03bcce
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 23135948817
noncomputable def c2034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf233f4ffdf0c83f130f43f000c00f003c4f3d
noncomputable def c2034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc30330fcf3ff3383cef03bf0e033bfce
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2034t⟩
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tl.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tr.values = true := by
  decide +kernel
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 23455948817
noncomputable def c2035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffffc83ce0c0fc32fcc8c3d00c00f13cf7cf2
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2035t⟩
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  decide +kernel
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 24095948817
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8cfd3ff7c320fc4c3d00c00f003c4f3d
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc33330fcf3ff3383cef03bf0e033bfce
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 23078348837
noncomputable def c2037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc320ffb3fe03c70f100c300c3330c3d
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2037t⟩
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  decide +kernel
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 23078348877
noncomputable def c2038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f70f130f40fd3333ccc00c0c30f0c00f1
noncomputable def c2038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cfff0f83fef0cb03e30fb3fe
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2038t⟩
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tl.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tr.values = true := by
  decide +kernel
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 23078348937
noncomputable def c2039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c83fe3cf40f130f4ccc00c030c3f33c32
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2039t⟩
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  decide +kernel
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part163
