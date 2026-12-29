import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece106 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨76965813944, 86586540687⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece107 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨76965813944, 86586540687⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece105 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨76965813944, 86586540687⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨76965813944, 86586540687⟩ ⟨0, 0⟩ broadPiece106 broadPiece107
private theorem broadPiece109 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨86586540687, 96207267430⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece110 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨86586540687, 96207267430⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece108 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨86586540687, 96207267430⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨86586540687, 96207267430⟩ ⟨0, 0⟩ broadPiece109 broadPiece110
private theorem broadPiece104 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨76965813944, 96207267430⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (76965813944) (86586540687) (96207267430) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece105 broadPiece108
private theorem broadPiece113 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨76965813944, 86586540687⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece114 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨76965813944, 86586540687⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece112 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨76965813944, 86586540687⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨76965813944, 86586540687⟩ ⟨0, 0⟩ broadPiece113 broadPiece114
private theorem broadPiece116 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨86586540687, 96207267430⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece117 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨86586540687, 96207267430⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece115 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨86586540687, 96207267430⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨86586540687, 96207267430⟩ ⟨0, 0⟩ broadPiece116 broadPiece117
private theorem broadPiece111 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨76965813944, 96207267430⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (76965813944) (86586540687) (96207267430) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece112 broadPiece115
private theorem broadPiece103 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨76965813944, 96207267430⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨76965813944, 96207267430⟩ ⟨0, 0⟩ broadPiece104 broadPiece111
private theorem broadPiece121 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨96207267430, 105827994173⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece122 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨96207267430, 105827994173⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece120 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨96207267430, 105827994173⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨96207267430, 105827994173⟩ ⟨0, 0⟩ broadPiece121 broadPiece122
private theorem broadPiece124 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨105827994173, 115448720916⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece125 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨105827994173, 115448720916⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece123 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨105827994173, 115448720916⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨105827994173, 115448720916⟩ ⟨0, 0⟩ broadPiece124 broadPiece125
private theorem broadPiece119 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨96207267430, 115448720916⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (96207267430) (105827994173) (115448720916) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece120 broadPiece123
private theorem broadPiece128 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨96207267430, 105827994173⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece129 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨96207267430, 105827994173⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece127 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨96207267430, 105827994173⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨96207267430, 105827994173⟩ ⟨0, 0⟩ broadPiece128 broadPiece129
private theorem broadPiece131 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨105827994173, 115448720916⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece132 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨105827994173, 115448720916⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece130 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨105827994173, 115448720916⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨105827994173, 115448720916⟩ ⟨0, 0⟩ broadPiece131 broadPiece132
private theorem broadPiece126 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨96207267430, 115448720916⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (96207267430) (105827994173) (115448720916) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece127 broadPiece130
private theorem broadPiece118 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨96207267430, 115448720916⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨96207267430, 115448720916⟩ ⟨0, 0⟩ broadPiece119 broadPiece126
private theorem broadPiece102 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨76965813944, 115448720916⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (76965813944) (96207267430) (115448720916) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece103 broadPiece118
private theorem broadPiece135 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨76965813944, 96207267430⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece136 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨76965813944, 96207267430⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece134 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨76965813944, 96207267430⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨76965813944, 96207267430⟩ ⟨0, 0⟩ broadPiece135 broadPiece136
private theorem broadPiece138 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨96207267430, 115448720916⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece139 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨96207267430, 115448720916⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece137 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨96207267430, 115448720916⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨96207267430, 115448720916⟩ ⟨0, 0⟩ broadPiece138 broadPiece139
private theorem broadPiece133 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨76965813944, 115448720916⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (76965813944) (96207267430) (115448720916) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece134 broadPiece137
private theorem broadPiece101 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨76965813944, 115448720916⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨76965813944, 115448720916⟩ ⟨0, 0⟩ broadPiece102 broadPiece133
private theorem broadPiece145 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨115448720916, 125069447659⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece146 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨115448720916, 125069447659⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece144 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨115448720916, 125069447659⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨115448720916, 125069447659⟩ ⟨0, 0⟩ broadPiece145 broadPiece146
private theorem broadPiece148 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨125069447659, 134690174402⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece149 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨125069447659, 134690174402⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece147 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨125069447659, 134690174402⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨125069447659, 134690174402⟩ ⟨0, 0⟩ broadPiece148 broadPiece149
private theorem broadPiece143 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨115448720916, 134690174402⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (115448720916) (125069447659) (134690174402) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece144 broadPiece147
private theorem broadPiece152 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨115448720916, 125069447659⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece153 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨115448720916, 125069447659⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece151 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨115448720916, 125069447659⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨115448720916, 125069447659⟩ ⟨0, 0⟩ broadPiece152 broadPiece153
private theorem broadPiece155 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨125069447659, 134690174402⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece156 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨125069447659, 134690174402⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece154 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨125069447659, 134690174402⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨125069447659, 134690174402⟩ ⟨0, 0⟩ broadPiece155 broadPiece156
private theorem broadPiece150 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨115448720916, 134690174402⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (115448720916) (125069447659) (134690174402) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece151 broadPiece154
private theorem broadPiece142 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨115448720916, 134690174402⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨115448720916, 134690174402⟩ ⟨0, 0⟩ broadPiece143 broadPiece150
private theorem broadPiece160 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨134690174402, 144310901145⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece161 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨134690174402, 144310901145⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece159 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨134690174402, 144310901145⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨134690174402, 144310901145⟩ ⟨0, 0⟩ broadPiece160 broadPiece161
private theorem broadPiece163 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨144310901145, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece164 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨144310901145, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece162 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨144310901145, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨144310901145, 153931627888⟩ ⟨0, 0⟩ broadPiece163 broadPiece164
private theorem broadPiece158 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨134690174402, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (134690174402) (144310901145) (153931627888) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece159 broadPiece162
private theorem broadPiece167 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨134690174402, 144310901145⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece168 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨134690174402, 144310901145⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece166 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨134690174402, 144310901145⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨134690174402, 144310901145⟩ ⟨0, 0⟩ broadPiece167 broadPiece168
private theorem broadPiece170 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨144310901145, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece171 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨144310901145, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece169 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨144310901145, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨144310901145, 153931627888⟩ ⟨0, 0⟩ broadPiece170 broadPiece171
private theorem broadPiece165 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨134690174402, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (134690174402) (144310901145) (153931627888) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece166 broadPiece169
private theorem broadPiece157 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨134690174402, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨134690174402, 153931627888⟩ ⟨0, 0⟩ broadPiece158 broadPiece165
private theorem broadPiece141 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨115448720916, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (115448720916) (134690174402) (153931627888) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece142 broadPiece157
private theorem broadPiece174 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨115448720916, 134690174402⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece175 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨115448720916, 134690174402⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece173 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨115448720916, 134690174402⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨115448720916, 134690174402⟩ ⟨0, 0⟩ broadPiece174 broadPiece175
private theorem broadPiece177 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨134690174402, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece178 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨134690174402, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece176 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨134690174402, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨134690174402, 153931627888⟩ ⟨0, 0⟩ broadPiece177 broadPiece178
private theorem broadPiece172 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨115448720916, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (115448720916) (134690174402) (153931627888) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece173 broadPiece176
private theorem broadPiece140 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨115448720916, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨115448720916, 153931627888⟩ ⟨0, 0⟩ broadPiece141 broadPiece172
private theorem broadPiece100 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨76965813944, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (76965813944) (115448720916) (153931627888) ⟨-422212465066, -382630046467⟩ ⟨0, 0⟩ broadPiece101 broadPiece140
private theorem broadPiece182 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨76965813944, 96207267430⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece183 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨96207267430, 115448720916⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece181 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨76965813944, 115448720916⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (76965813944) (96207267430) (115448720916) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece182 broadPiece183
private theorem broadPiece184 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨76965813944, 115448720916⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece180 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨76965813944, 115448720916⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨76965813944, 115448720916⟩ ⟨0, 0⟩ broadPiece181 broadPiece184
private theorem broadPiece187 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨115448720916, 134690174402⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece188 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨134690174402, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece186 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨115448720916, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (115448720916) (134690174402) (153931627888) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece187 broadPiece188
private theorem broadPiece189 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨115448720916, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece185 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨115448720916, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨115448720916, 153931627888⟩ ⟨0, 0⟩ broadPiece186 broadPiece189
private theorem broadPiece179 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨76965813944, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (76965813944) (115448720916) (153931627888) ⟨-382630046467, -343047627867⟩ ⟨0, 0⟩ broadPiece180 broadPiece185
theorem broadPiece99 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨76965813944, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-382630046467) (-343047627867) ⟨76965813944, 153931627888⟩ ⟨0, 0⟩ broadPiece100 broadPiece179

end Tridisk.Certificates.TriangleDerivativeChecks
