import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem innerPiece138 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨307863255777, 327104709263⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece139 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨307863255777, 327104709263⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece137 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨307863255777, 327104709263⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨307863255777, 327104709263⟩ ⟨0, 0⟩ innerPiece138 innerPiece139
private theorem innerPiece141 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨327104709263, 346346162749⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece142 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨327104709263, 346346162749⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece140 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨327104709263, 346346162749⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨327104709263, 346346162749⟩ ⟨0, 0⟩ innerPiece141 innerPiece142
private theorem innerPiece136 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨307863255777, 346346162749⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (307863255777) (327104709263) (346346162749) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece137 innerPiece140
private theorem innerPiece143 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨307863255777, 346346162749⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece135 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨307863255777, 346346162749⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨307863255777, 346346162749⟩ ⟨0, 0⟩ innerPiece136 innerPiece143
private theorem innerPiece147 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨346346162749, 365587616235⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece148 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨346346162749, 365587616235⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece146 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨346346162749, 365587616235⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨346346162749, 365587616235⟩ ⟨0, 0⟩ innerPiece147 innerPiece148
private theorem innerPiece150 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨365587616235, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece151 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨365587616235, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece149 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨365587616235, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨365587616235, 384829069721⟩ ⟨0, 0⟩ innerPiece150 innerPiece151
private theorem innerPiece145 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨346346162749, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (346346162749) (365587616235) (384829069721) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece146 innerPiece149
private theorem innerPiece152 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨346346162749, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece144 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨346346162749, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨346346162749, 384829069721⟩ ⟨0, 0⟩ innerPiece145 innerPiece152
private theorem innerPiece134 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨307863255777, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (307863255777) (346346162749) (384829069721) ⟨-140737488356, -70368744178⟩ ⟨0, 0⟩ innerPiece135 innerPiece144
private theorem innerPiece155 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨307863255777, 346346162749⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece156 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨307863255777, 346346162749⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece154 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨307863255777, 346346162749⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨307863255777, 346346162749⟩ ⟨0, 0⟩ innerPiece155 innerPiece156
private theorem innerPiece158 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨346346162749, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece159 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨346346162749, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece157 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨346346162749, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨346346162749, 384829069721⟩ ⟨0, 0⟩ innerPiece158 innerPiece159
private theorem innerPiece153 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨307863255777, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (307863255777) (346346162749) (384829069721) ⟨-70368744178, 0⟩ ⟨0, 0⟩ innerPiece154 innerPiece157
private theorem innerPiece133 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨307863255777, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-70368744178) (0) ⟨307863255777, 384829069721⟩ ⟨0, 0⟩ innerPiece134 innerPiece153
private theorem innerPiece165 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨384829069721, 404070523207⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece166 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨384829069721, 404070523207⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece164 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨384829069721, 404070523207⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨384829069721, 404070523207⟩ ⟨0, 0⟩ innerPiece165 innerPiece166
private theorem innerPiece168 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨404070523207, 423311976693⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece169 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨404070523207, 423311976693⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece167 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨404070523207, 423311976693⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨404070523207, 423311976693⟩ ⟨0, 0⟩ innerPiece168 innerPiece169
private theorem innerPiece163 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨384829069721, 423311976693⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (384829069721) (404070523207) (423311976693) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece164 innerPiece167
private theorem innerPiece170 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨384829069721, 423311976693⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece162 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨384829069721, 423311976693⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨384829069721, 423311976693⟩ ⟨0, 0⟩ innerPiece163 innerPiece170
private theorem innerPiece174 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨423311976693, 442553430179⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece175 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨423311976693, 442553430179⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece173 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨423311976693, 442553430179⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨423311976693, 442553430179⟩ ⟨0, 0⟩ innerPiece174 innerPiece175
private theorem innerPiece177 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨442553430179, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece178 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨442553430179, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece176 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨442553430179, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨442553430179, 461794883666⟩ ⟨0, 0⟩ innerPiece177 innerPiece178
private theorem innerPiece172 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨423311976693, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (423311976693) (442553430179) (461794883666) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece173 innerPiece176
private theorem innerPiece179 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨423311976693, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece171 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨423311976693, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨423311976693, 461794883666⟩ ⟨0, 0⟩ innerPiece172 innerPiece179
private theorem innerPiece161 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨384829069721, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (384829069721) (423311976693) (461794883666) ⟨-140737488356, -70368744178⟩ ⟨0, 0⟩ innerPiece162 innerPiece171
private theorem innerPiece182 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨384829069721, 423311976693⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece183 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨384829069721, 423311976693⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece181 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨384829069721, 423311976693⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨384829069721, 423311976693⟩ ⟨0, 0⟩ innerPiece182 innerPiece183
private theorem innerPiece185 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨423311976693, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece186 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨423311976693, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece184 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨423311976693, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨423311976693, 461794883666⟩ ⟨0, 0⟩ innerPiece185 innerPiece186
private theorem innerPiece180 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨384829069721, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (384829069721) (423311976693) (461794883666) ⟨-70368744178, 0⟩ ⟨0, 0⟩ innerPiece181 innerPiece184
private theorem innerPiece160 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨384829069721, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-70368744178) (0) ⟨384829069721, 461794883666⟩ ⟨0, 0⟩ innerPiece161 innerPiece180
private theorem innerPiece132 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨307863255777, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (307863255777) (384829069721) (461794883666) ⟨-140737488356, 0⟩ ⟨0, 0⟩ innerPiece133 innerPiece160
private theorem innerPiece189 : HasBounds .innerCurvature (RectB ⟨0, 70368744178⟩ ⟨307863255777, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece190 : HasBounds .innerCurvature (RectB ⟨70368744178, 140737488356⟩ ⟨307863255777, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece188 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨307863255777, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (0) (70368744178) (140737488356) ⟨307863255777, 384829069721⟩ ⟨0, 0⟩ innerPiece189 innerPiece190
private theorem innerPiece192 : HasBounds .innerCurvature (RectB ⟨0, 70368744178⟩ ⟨384829069721, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece193 : HasBounds .innerCurvature (RectB ⟨70368744178, 140737488356⟩ ⟨384829069721, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece191 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨384829069721, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (0) (70368744178) (140737488356) ⟨384829069721, 461794883666⟩ ⟨0, 0⟩ innerPiece192 innerPiece193
private theorem innerPiece187 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨307863255777, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (307863255777) (384829069721) (461794883666) ⟨0, 140737488356⟩ ⟨0, 0⟩ innerPiece188 innerPiece191
private theorem innerPiece131 : HasBounds .innerCurvature (RectB ⟨-140737488356, 140737488356⟩ ⟨307863255777, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (0) (140737488356) ⟨307863255777, 461794883666⟩ ⟨0, 0⟩ innerPiece132 innerPiece187
private theorem innerPiece201 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨461794883666, 481036337152⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece202 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨461794883666, 481036337152⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece200 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨461794883666, 481036337152⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨461794883666, 481036337152⟩ ⟨0, 0⟩ innerPiece201 innerPiece202
private theorem innerPiece204 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨481036337152, 500277790638⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece205 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨481036337152, 500277790638⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece203 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨481036337152, 500277790638⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨481036337152, 500277790638⟩ ⟨0, 0⟩ innerPiece204 innerPiece205
private theorem innerPiece199 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨461794883666, 500277790638⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (461794883666) (481036337152) (500277790638) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece200 innerPiece203
private theorem innerPiece206 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨461794883666, 500277790638⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece198 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨461794883666, 500277790638⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨461794883666, 500277790638⟩ ⟨0, 0⟩ innerPiece199 innerPiece206
private theorem innerPiece210 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨500277790638, 519519244124⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece211 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨500277790638, 519519244124⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece209 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨500277790638, 519519244124⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨500277790638, 519519244124⟩ ⟨0, 0⟩ innerPiece210 innerPiece211
private theorem innerPiece213 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨519519244124, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece214 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨519519244124, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece212 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨519519244124, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨519519244124, 538760697610⟩ ⟨0, 0⟩ innerPiece213 innerPiece214
private theorem innerPiece208 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨500277790638, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (500277790638) (519519244124) (538760697610) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece209 innerPiece212
private theorem innerPiece215 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨500277790638, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece207 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨500277790638, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨500277790638, 538760697610⟩ ⟨0, 0⟩ innerPiece208 innerPiece215
private theorem innerPiece197 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨461794883666, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (461794883666) (500277790638) (538760697610) ⟨-140737488356, -70368744178⟩ ⟨0, 0⟩ innerPiece198 innerPiece207
private theorem innerPiece218 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨461794883666, 500277790638⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece219 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨461794883666, 500277790638⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece217 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨461794883666, 500277790638⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨461794883666, 500277790638⟩ ⟨0, 0⟩ innerPiece218 innerPiece219
private theorem innerPiece221 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨500277790638, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece222 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨500277790638, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece220 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨500277790638, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨500277790638, 538760697610⟩ ⟨0, 0⟩ innerPiece221 innerPiece222
private theorem innerPiece216 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨461794883666, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (461794883666) (500277790638) (538760697610) ⟨-70368744178, 0⟩ ⟨0, 0⟩ innerPiece217 innerPiece220
private theorem innerPiece196 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨461794883666, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-70368744178) (0) ⟨461794883666, 538760697610⟩ ⟨0, 0⟩ innerPiece197 innerPiece216
private theorem innerPiece228 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨538760697610, 558002151096⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece229 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨538760697610, 558002151096⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece227 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨538760697610, 558002151096⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨538760697610, 558002151096⟩ ⟨0, 0⟩ innerPiece228 innerPiece229
private theorem innerPiece231 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨558002151096, 577243604582⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece232 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨558002151096, 577243604582⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece230 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨558002151096, 577243604582⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨558002151096, 577243604582⟩ ⟨0, 0⟩ innerPiece231 innerPiece232
private theorem innerPiece226 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨538760697610, 577243604582⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (538760697610) (558002151096) (577243604582) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece227 innerPiece230
private theorem innerPiece233 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨538760697610, 577243604582⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece225 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨538760697610, 577243604582⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨538760697610, 577243604582⟩ ⟨0, 0⟩ innerPiece226 innerPiece233
private theorem innerPiece237 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨577243604582, 596485058068⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece238 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨577243604582, 596485058068⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece236 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨577243604582, 596485058068⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨577243604582, 596485058068⟩ ⟨0, 0⟩ innerPiece237 innerPiece238
private theorem innerPiece240 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨596485058068, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece241 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨596485058068, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece239 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨596485058068, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨596485058068, 615726511555⟩ ⟨0, 0⟩ innerPiece240 innerPiece241
private theorem innerPiece235 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨577243604582, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (577243604582) (596485058068) (615726511555) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece236 innerPiece239
private theorem innerPiece242 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨577243604582, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece234 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨577243604582, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨577243604582, 615726511555⟩ ⟨0, 0⟩ innerPiece235 innerPiece242
private theorem innerPiece224 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨538760697610, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (538760697610) (577243604582) (615726511555) ⟨-140737488356, -70368744178⟩ ⟨0, 0⟩ innerPiece225 innerPiece234
private theorem innerPiece245 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨538760697610, 577243604582⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece246 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨538760697610, 577243604582⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece244 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨538760697610, 577243604582⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨538760697610, 577243604582⟩ ⟨0, 0⟩ innerPiece245 innerPiece246
private theorem innerPiece248 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨577243604582, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece249 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨577243604582, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece247 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨577243604582, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨577243604582, 615726511555⟩ ⟨0, 0⟩ innerPiece248 innerPiece249
private theorem innerPiece243 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨538760697610, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (538760697610) (577243604582) (615726511555) ⟨-70368744178, 0⟩ ⟨0, 0⟩ innerPiece244 innerPiece247
private theorem innerPiece223 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨538760697610, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-70368744178) (0) ⟨538760697610, 615726511555⟩ ⟨0, 0⟩ innerPiece224 innerPiece243
private theorem innerPiece195 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨461794883666, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (461794883666) (538760697610) (615726511555) ⟨-140737488356, 0⟩ ⟨0, 0⟩ innerPiece196 innerPiece223
private theorem innerPiece252 : HasBounds .innerCurvature (RectB ⟨0, 70368744178⟩ ⟨461794883666, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece253 : HasBounds .innerCurvature (RectB ⟨70368744178, 140737488356⟩ ⟨461794883666, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece251 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨461794883666, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (0) (70368744178) (140737488356) ⟨461794883666, 538760697610⟩ ⟨0, 0⟩ innerPiece252 innerPiece253
private theorem innerPiece255 : HasBounds .innerCurvature (RectB ⟨0, 70368744178⟩ ⟨538760697610, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece256 : HasBounds .innerCurvature (RectB ⟨70368744178, 140737488356⟩ ⟨538760697610, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece254 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨538760697610, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (0) (70368744178) (140737488356) ⟨538760697610, 615726511555⟩ ⟨0, 0⟩ innerPiece255 innerPiece256
private theorem innerPiece250 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨461794883666, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (461794883666) (538760697610) (615726511555) ⟨0, 140737488356⟩ ⟨0, 0⟩ innerPiece251 innerPiece254
private theorem innerPiece194 : HasBounds .innerCurvature (RectB ⟨-140737488356, 140737488356⟩ ⟨461794883666, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (0) (140737488356) ⟨461794883666, 615726511555⟩ ⟨0, 0⟩ innerPiece195 innerPiece250
theorem innerPiece130 : HasBounds .innerCurvature (RectB ⟨-140737488356, 140737488356⟩ ⟨307863255777, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (307863255777) (461794883666) (615726511555) ⟨-140737488356, 140737488356⟩ ⟨0, 0⟩ innerPiece131 innerPiece194

end Tridisk.Certificates.TriangleDerivativeChecks
