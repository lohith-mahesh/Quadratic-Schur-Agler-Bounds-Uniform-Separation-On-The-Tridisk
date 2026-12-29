import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece848 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨615726511555, 625347238298⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece849 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨615726511555, 625347238298⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece847 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨615726511555, 625347238298⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨615726511555, 625347238298⟩ ⟨0, 0⟩ broadPiece848 broadPiece849
private theorem broadPiece851 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨625347238298, 634967965041⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece852 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨625347238298, 634967965041⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece850 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨625347238298, 634967965041⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨625347238298, 634967965041⟩ ⟨0, 0⟩ broadPiece851 broadPiece852
private theorem broadPiece846 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨615726511555, 634967965041⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (615726511555) (625347238298) (634967965041) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece847 broadPiece850
private theorem broadPiece854 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨615726511555, 625347238298⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece855 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨625347238298, 634967965041⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece853 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨615726511555, 634967965041⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (615726511555) (625347238298) (634967965041) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece854 broadPiece855
private theorem broadPiece845 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨615726511555, 634967965041⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨615726511555, 634967965041⟩ ⟨0, 0⟩ broadPiece846 broadPiece853
private theorem broadPiece859 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨634967965041, 644588691784⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece860 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨634967965041, 644588691784⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece858 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨634967965041, 644588691784⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨634967965041, 644588691784⟩ ⟨0, 0⟩ broadPiece859 broadPiece860
private theorem broadPiece862 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨644588691784, 654209418527⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece863 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨644588691784, 654209418527⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece861 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨644588691784, 654209418527⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨644588691784, 654209418527⟩ ⟨0, 0⟩ broadPiece862 broadPiece863
private theorem broadPiece857 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨634967965041, 654209418527⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (634967965041) (644588691784) (654209418527) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece858 broadPiece861
private theorem broadPiece865 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨634967965041, 644588691784⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece866 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨644588691784, 654209418527⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece864 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨634967965041, 654209418527⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (634967965041) (644588691784) (654209418527) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece865 broadPiece866
private theorem broadPiece856 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨634967965041, 654209418527⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨634967965041, 654209418527⟩ ⟨0, 0⟩ broadPiece857 broadPiece864
private theorem broadPiece844 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨615726511555, 654209418527⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (615726511555) (634967965041) (654209418527) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece845 broadPiece856
private theorem broadPiece869 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨615726511555, 634967965041⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece870 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨615726511555, 634967965041⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece868 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨615726511555, 634967965041⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨615726511555, 634967965041⟩ ⟨0, 0⟩ broadPiece869 broadPiece870
private theorem broadPiece872 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨634967965041, 654209418527⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece873 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨634967965041, 654209418527⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece871 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨634967965041, 654209418527⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨634967965041, 654209418527⟩ ⟨0, 0⟩ broadPiece872 broadPiece873
private theorem broadPiece867 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨615726511555, 654209418527⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (615726511555) (634967965041) (654209418527) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece868 broadPiece871
private theorem broadPiece843 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨615726511555, 654209418527⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨615726511555, 654209418527⟩ ⟨0, 0⟩ broadPiece844 broadPiece867
private theorem broadPiece879 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨654209418527, 663830145270⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece880 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨654209418527, 663830145270⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece878 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨654209418527, 663830145270⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨654209418527, 663830145270⟩ ⟨0, 0⟩ broadPiece879 broadPiece880
private theorem broadPiece882 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨663830145270, 673450872013⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece883 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨663830145270, 673450872013⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece881 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨663830145270, 673450872013⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨663830145270, 673450872013⟩ ⟨0, 0⟩ broadPiece882 broadPiece883
private theorem broadPiece877 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨654209418527, 673450872013⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (654209418527) (663830145270) (673450872013) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece878 broadPiece881
private theorem broadPiece885 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨654209418527, 663830145270⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece886 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨663830145270, 673450872013⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece884 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨654209418527, 673450872013⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (654209418527) (663830145270) (673450872013) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece885 broadPiece886
private theorem broadPiece876 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨654209418527, 673450872013⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨654209418527, 673450872013⟩ ⟨0, 0⟩ broadPiece877 broadPiece884
private theorem broadPiece890 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨673450872013, 683071598756⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece891 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨673450872013, 683071598756⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece889 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨673450872013, 683071598756⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨673450872013, 683071598756⟩ ⟨0, 0⟩ broadPiece890 broadPiece891
private theorem broadPiece893 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨683071598756, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece894 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨683071598756, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece892 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨683071598756, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨683071598756, 692692325499⟩ ⟨0, 0⟩ broadPiece893 broadPiece894
private theorem broadPiece888 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨673450872013, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (673450872013) (683071598756) (692692325499) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece889 broadPiece892
private theorem broadPiece896 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨673450872013, 683071598756⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece897 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨683071598756, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece895 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨673450872013, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (673450872013) (683071598756) (692692325499) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece896 broadPiece897
private theorem broadPiece887 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨673450872013, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨673450872013, 692692325499⟩ ⟨0, 0⟩ broadPiece888 broadPiece895
private theorem broadPiece875 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨654209418527, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (654209418527) (673450872013) (692692325499) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece876 broadPiece887
private theorem broadPiece900 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨654209418527, 673450872013⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece901 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨654209418527, 673450872013⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece899 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨654209418527, 673450872013⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨654209418527, 673450872013⟩ ⟨0, 0⟩ broadPiece900 broadPiece901
private theorem broadPiece903 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨673450872013, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece904 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨673450872013, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece902 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨673450872013, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨673450872013, 692692325499⟩ ⟨0, 0⟩ broadPiece903 broadPiece904
private theorem broadPiece898 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨654209418527, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (654209418527) (673450872013) (692692325499) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece899 broadPiece902
private theorem broadPiece874 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨654209418527, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨654209418527, 692692325499⟩ ⟨0, 0⟩ broadPiece875 broadPiece898
private theorem broadPiece842 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨615726511555, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (615726511555) (654209418527) (692692325499) ⟨-422212465066, -382630046467⟩ ⟨0, 0⟩ broadPiece843 broadPiece874
private theorem broadPiece908 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨615726511555, 634967965041⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece909 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨634967965041, 654209418527⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece907 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨615726511555, 654209418527⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (615726511555) (634967965041) (654209418527) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece908 broadPiece909
private theorem broadPiece910 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨615726511555, 654209418527⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece906 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨615726511555, 654209418527⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨615726511555, 654209418527⟩ ⟨0, 0⟩ broadPiece907 broadPiece910
private theorem broadPiece913 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨654209418527, 673450872013⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece914 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨673450872013, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece912 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨654209418527, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (654209418527) (673450872013) (692692325499) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece913 broadPiece914
private theorem broadPiece915 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨654209418527, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece911 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨654209418527, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨654209418527, 692692325499⟩ ⟨0, 0⟩ broadPiece912 broadPiece915
private theorem broadPiece905 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨615726511555, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (615726511555) (654209418527) (692692325499) ⟨-382630046467, -343047627867⟩ ⟨0, 0⟩ broadPiece906 broadPiece911
theorem broadPiece841 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨615726511555, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-382630046467) (-343047627867) ⟨615726511555, 692692325499⟩ ⟨0, 0⟩ broadPiece842 broadPiece905

end Tridisk.Certificates.TriangleDerivativeChecks
