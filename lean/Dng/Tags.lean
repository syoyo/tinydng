import Dng.Basic

/-!
# TIFF / DNG tag and type constants

Only tags that participate in the executable specification are listed.  The
numeric values are the EXIF/TIFF/DNG assignments used by `tinydng v3`.
-/

namespace Dng

/-! ## TIFF field types -/

def typeByte : UInt16 := 1
def typeAscii : UInt16 := 2
def typeShort : UInt16 := 3
def typeLong : UInt16 := 4
def typeRational : UInt16 := 5
def typeSByte : UInt16 := 6
def typeUndefined : UInt16 := 7
def typeSShort : UInt16 := 8
def typeSLong : UInt16 := 9
def typeSRational : UInt16 := 10
def typeFloat : UInt16 := 11
def typeDouble : UInt16 := 12
def typeIFD : UInt16 := 13
def typeLong8 : UInt16 := 16
def typeSLong8 : UInt16 := 17
def typeIFD8 : UInt16 := 18

def tiffTypeSize (typ : UInt16) : Nat :=
  match typ with
  | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 4 | 5 => 8 | 6 => 1 | 7 => 1
  | 8 => 2 | 9 => 4 | 10 => 8 | 11 => 4 | 12 => 8 | 13 => 4
  | 16 => 8 | 17 => 8 | 18 => 8
  | _ => 0

/-! ## Baseline TIFF tags -/

def tagImageWidth : UInt16 := 0x0100
def tagImageLength : UInt16 := 0x0101
def tagBitsPerSample : UInt16 := 0x0102
def tagCompression : UInt16 := 0x0103
def tagPhotometric : UInt16 := 0x0106
def tagImageDescription : UInt16 := 0x010E
def tagMake : UInt16 := 0x010F
def tagModel : UInt16 := 0x0110
def tagStripOffsets : UInt16 := 0x0111
def tagOrientation : UInt16 := 0x0112
def tagSamplesPerPixel : UInt16 := 0x0115
def tagRowsPerStrip : UInt16 := 0x0116
def tagStripByteCounts : UInt16 := 0x0117
def tagPlanarConfiguration : UInt16 := 0x011C
def tagSoftware : UInt16 := 0x0131
def tagDateTime : UInt16 := 0x0132
def tagSubIFDs : UInt16 := 0x014A
def tagSampleFormat : UInt16 := 0x0153

def tagExposureTime : UInt16 := 0x829A
def tagExifIFD : UInt16 := 0x8769
def tagISOSpeedRatings : UInt16 := 0x8827
def tagShutterSpeedValue : UInt16 := 0x9201
def tagApertureValue : UInt16 := 0x9202
def tagTileWidth : UInt16 := 0x0142
def tagTileLength : UInt16 := 0x0143
def tagTileOffsets : UInt16 := 0x0144
def tagTileByteCounts : UInt16 := 0x0145
def tagPredictor : UInt16 := 0x013D
def tagJPEGInterchangeFormat : UInt16 := 0x0201
def tagJPEGInterchangeFormatLength : UInt16 := 0x0202

/-! ## DNG tags -/

def tagDNGVersion : UInt16 := 0xC612
def tagCFAPlaneColor : UInt16 := 0xC616
def tagCFALayout : UInt16 := 0xC617
def tagLinearizationTable : UInt16 := 0xC618
def tagBlackLevel : UInt16 := 0xC61A
def tagWhiteLevel : UInt16 := 0xC61B
def tagColorMatrix1 : UInt16 := 0xC61F
def tagColorMatrix2 : UInt16 := 0xC620
def tagCameraCalibration1 : UInt16 := 0xC621
def tagCameraCalibration2 : UInt16 := 0xC622
def tagAnalogBalance : UInt16 := 0xC625
def tagAsShotNeutral : UInt16 := 0xC626
def tagCalibrationIlluminant1 : UInt16 := 0xC635
def tagCalibrationIlluminant2 : UInt16 := 0xC636
def tagActiveArea : UInt16 := 0xC63B
def tagProfileName : UInt16 := 0xC660
def tagProfileToneCurve : UInt16 := 0xC664
def tagProfileEmbedPolicy : UInt16 := 0xC665
def tagForwardMatrix1 : UInt16 := 0xC667
def tagForwardMatrix2 : UInt16 := 0xC668
def tagOpcodeList1 : UInt16 := 0xC675
def tagOpcodeList2 : UInt16 := 0xC676
def tagOpcodeList3 : UInt16 := 0xC677
def tagNoiseProfile : UInt16 := 0xC678
def tagDefaultBlackRender : UInt16 := 0xC679
def tagSemanticName : UInt16 := 0xC6F3
def tagCR2Slices : UInt16 := 0xC640

def tagCFARepeatPatternDim : UInt16 := 0x828D
def tagCFAPattern : UInt16 := 0x828E

end Dng
