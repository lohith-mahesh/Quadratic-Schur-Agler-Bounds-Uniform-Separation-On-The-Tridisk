import Tridisk.Certificates.BalancedPlane

namespace Tridisk.Certificates.BalancedPlane

set_option maxHeartbeats 0
set_option maxRecDepth 4000

def hint56 : Tree := (.split (.split (.split (.split (.leaf (.pair 160 149))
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
(.leaf (.pair 222 160)))))
theorem hint56_checked : hint56.check 6 (prefixBox 6 0 56 initialBox) = true := by decide +kernel

def hint57 : Tree := (.split (.split (.split (.split (.split (.leaf (.pair 166 144))
(.leaf (.pair 166 144)))
(.leaf (.pair 165 128)))
(.split (.leaf (.pair 165 128))
(.leaf (.pair 165 128))))
(.split (.split (.leaf (.pair 165 128))
(.leaf (.pair 166 128)))
(.split (.leaf (.pair 165 128))
(.leaf (.pair 166 128)))))
(.split (.split (.split (.leaf (.pair 165 128))
(.leaf (.pair 165 128)))
(.split (.leaf (.pair 165 128))
(.leaf (.pair 165 128))))
(.split (.split (.leaf (.pair 165 128))
(.leaf (.pair 166 128)))
(.split (.leaf (.pair 165 128))
(.leaf (.pair 166 128))))))
theorem hint57_checked : hint57.check 6 (prefixBox 6 0 57 initialBox) = true := by decide +kernel

def hint58 : Tree := (.split (.split (.leaf (.pair 205 129))
(.leaf (.pair 205 129)))
(.split (.leaf (.pair 205 129))
(.leaf (.pair 205 129))))
theorem hint58_checked : hint58.check 6 (prefixBox 6 0 58 initialBox) = true := by decide +kernel

def hint59 : Tree := (.split (.split (.split (.leaf (.pair 205 130))
(.leaf (.pair 205 130)))
(.leaf (.pair 205 203)))
(.split (.split (.leaf (.pair 205 130))
(.leaf (.pair 222 130)))
(.leaf (.pair 205 203))))
theorem hint59_checked : hint59.check 6 (prefixBox 6 0 59 initialBox) = true := by decide +kernel

def hint60 : Tree := (.split (.split (.split (.split (.split (.leaf (.pair 238 163))
(.leaf (.pair 238 163)))
(.split (.leaf (.pair 238 163))
(.leaf (.pair 238 163))))
(.split (.split (.leaf (.pair 238 163))
(.leaf (.pair 238 163)))
(.split (.leaf (.pair 238 163))
(.leaf (.pair 238 163)))))
(.split (.split (.leaf (.pair 222 145))
(.leaf (.pair 222 145)))
(.split (.leaf (.pair 222 145))
(.leaf (.pair 222 145)))))
(.split (.split (.split (.split (.leaf (.pair 238 163))
(.leaf (.pair 238 163)))
(.split (.leaf (.pair 238 163))
(.leaf (.pair 238 163))))
(.split (.split (.leaf (.pair 238 163))
(.leaf (.pair 166 144)))
(.split (.leaf (.pair 238 163))
(.leaf (.pair 238 163)))))
(.split (.split (.leaf (.pair 222 145))
(.leaf (.pair 222 145)))
(.split (.leaf (.pair 222 145))
(.leaf (.pair 222 145))))))
theorem hint60_checked : hint60.check 6 (prefixBox 6 0 60 initialBox) = true := by decide +kernel

def hint61 : Tree := (.split (.split (.split (.split (.leaf (.pair 237 151))
(.leaf (.pair 237 151)))
(.split (.leaf (.pair 237 151))
(.leaf (.pair 237 151))))
(.split (.split (.leaf (.pair 237 151))
(.leaf (.pair 168 128)))
(.split (.leaf (.pair 237 151))
(.leaf (.pair 168 128)))))
(.split (.split (.split (.leaf (.pair 237 151))
(.leaf (.pair 237 151)))
(.split (.leaf (.pair 237 151))
(.leaf (.pair 237 151))))
(.split (.split (.leaf (.pair 237 151))
(.leaf (.pair 168 128)))
(.split (.leaf (.pair 237 151))
(.leaf (.pair 168 128))))))
theorem hint61_checked : hint61.check 6 (prefixBox 6 0 61 initialBox) = true := by decide +kernel

def hint62 : Tree := (.split (.split (.leaf (.pair 221 131))
(.leaf (.pair 205 145)))
(.split (.leaf (.pair 221 131))
(.leaf (.pair 205 145))))
theorem hint62_checked : hint62.check 6 (prefixBox 6 0 62 initialBox) = true := by decide +kernel

def hint63 : Tree := (.split (.split (.split (.leaf (.pair 223 204))
(.leaf (.pair 152 113)))
(.leaf (.pair 224 113)))
(.split (.split (.leaf (.pair 152 113))
(.leaf (.pair 152 113)))
(.leaf (.pair 224 113))))
theorem hint63_checked : hint63.check 6 (prefixBox 6 0 63 initialBox) = true := by decide +kernel


end Tridisk.Certificates.BalancedPlane
