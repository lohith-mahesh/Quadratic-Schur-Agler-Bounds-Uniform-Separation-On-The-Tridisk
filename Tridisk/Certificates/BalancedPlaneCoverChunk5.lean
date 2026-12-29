import Tridisk.Certificates.BalancedPlane

namespace Tridisk.Certificates.BalancedPlane

set_option maxHeartbeats 0
set_option maxRecDepth 4000

def hint40 : Tree := (.split (.split (.split (.split (.leaf (.pair 160 149))
(.leaf (.pair 160 149)))
(.split (.leaf (.pair 160 149))
(.leaf (.pair 160 149))))
(.split (.split (.leaf (.pair 160 149))
(.leaf (.pair 222 160)))
(.split (.leaf (.pair 160 149))
(.leaf (.pair 222 160)))))
(.split (.split (.split (.leaf (.pair 160 149))
(.leaf (.pair 160 149)))
(.split (.leaf (.pair 160 149))
(.leaf (.pair 160 149))))
(.split (.split (.leaf (.pair 160 149))
(.leaf (.pair 222 160)))
(.split (.leaf (.pair 160 149))
(.leaf (.pair 222 160))))))
theorem hint40_checked : hint40.check 6 (prefixBox 6 0 40 initialBox) = true := by decide +kernel

def hint41 : Tree := (.split (.split (.split (.split (.split (.leaf (.pair 166 144))
(.leaf (.pair 166 144)))
(.split (.leaf (.pair 238 163))
(.leaf (.pair 237 166))))
(.split (.split (.leaf (.pair 166 144))
(.leaf (.pair 166 144)))
(.split (.leaf (.pair 237 166))
(.leaf (.pair 237 166)))))
(.split (.split (.split (.leaf (.pair 238 163))
(.leaf (.pair 238 163)))
(.leaf (.pair 222 145)))
(.split (.split (.leaf (.pair 237 166))
(.leaf (.pair 237 166)))
(.leaf (.pair 166 128)))))
(.split (.split (.split (.split (.leaf (.pair 166 144))
(.leaf (.pair 166 144)))
(.split (.leaf (.pair 237 166))
(.leaf (.pair 237 166))))
(.split (.split (.leaf (.pair 166 144))
(.leaf (.pair 166 144)))
(.leaf (.pair 165 128))))
(.split (.split (.leaf (.pair 165 128))
(.leaf (.pair 166 128)))
(.split (.leaf (.pair 165 128))
(.leaf (.pair 166 128))))))
theorem hint41_checked : hint41.check 6 (prefixBox 6 0 41 initialBox) = true := by decide +kernel

def hint42 : Tree := (.split (.split (.leaf (.pair 205 160))
(.leaf (.pair 219 205)))
(.split (.leaf (.pair 205 160))
(.leaf (.pair 205 160))))
theorem hint42_checked : hint42.check 6 (prefixBox 6 0 42 initialBox) = true := by decide +kernel

def hint43 : Tree := (.split (.split (.split (.leaf (.pair 221 131))
(.leaf (.pair 221 131)))
(.leaf (.pair 205 203)))
(.split (.leaf (.pair 223 204))
(.leaf (.pair 205 203))))
theorem hint43_checked : hint43.check 6 (prefixBox 6 0 43 initialBox) = true := by decide +kernel

def hint44 : Tree := (.split (.split (.split (.split (.leaf (.pair 239 160))
(.leaf (.pair 239 2)))
(.split (.split (.leaf (.pair 160 149))
(.leaf (.pair 160 149)))
(.leaf (.pair 223 144))))
(.split (.split (.leaf (.pair 223 144))
(.leaf (.pair 222 2)))
(.split (.leaf (.pair 223 144))
(.leaf (.pair 222 145)))))
(.split (.split (.split (.split (.leaf (.pair 238 163))
(.leaf (.pair 238 163)))
(.leaf (.pair 223 144)))
(.split (.split (.leaf (.pair 238 163))
(.leaf (.pair 238 163)))
(.leaf (.pair 223 144))))
(.split (.split (.leaf (.pair 223 144))
(.leaf (.pair 222 145)))
(.split (.leaf (.pair 222 145))
(.leaf (.pair 222 145))))))
theorem hint44_checked : hint44.check 6 (prefixBox 6 0 44 initialBox) = true := by decide +kernel

def hint45 : Tree := (.split (.split (.split (.split (.leaf (.pair 165 128))
(.leaf (.pair 165 128)))
(.split (.leaf (.pair 165 128))
(.leaf (.pair 165 128))))
(.split (.split (.leaf (.pair 165 128))
(.leaf (.pair 165 128)))
(.split (.leaf (.pair 165 128))
(.leaf (.pair 165 128)))))
(.split (.split (.split (.leaf (.pair 165 128))
(.leaf (.pair 165 128)))
(.split (.leaf (.pair 237 151))
(.leaf (.pair 237 151))))
(.split (.split (.leaf (.pair 165 128))
(.leaf (.pair 165 128)))
(.split (.leaf (.pair 237 151))
(.leaf (.pair 165 128))))))
theorem hint45_checked : hint45.check 6 (prefixBox 6 0 45 initialBox) = true := by decide +kernel

def hint46 : Tree := (.split (.split (.leaf (.pair 205 129))
(.leaf (.pair 205 129)))
(.split (.leaf (.pair 205 145))
(.leaf (.pair 205 129))))
theorem hint46_checked : hint46.check 6 (prefixBox 6 0 46 initialBox) = true := by decide +kernel

def hint47 : Tree := (.split (.split (.split (.leaf (.pair 222 130))
(.leaf (.pair 222 130)))
(.leaf (.pair 205 203)))
(.split (.split (.leaf (.pair 222 130))
(.leaf (.pair 223 204)))
(.leaf (.pair 224 113))))
theorem hint47_checked : hint47.check 6 (prefixBox 6 0 47 initialBox) = true := by decide +kernel


end Tridisk.Certificates.BalancedPlane
