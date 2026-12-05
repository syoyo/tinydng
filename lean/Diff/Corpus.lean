import Std

namespace Diff

/-- Corpus paths, relative to the `lean` package directory. -/
def corpus : List String :=
  [ "tests/corpus/colorchart.dng"
  , "tests/corpus/tests_data/lzw_rgb8.tiff"
  , "tests/corpus/tests_data/packbits_rgb8.tiff"
  , "tests/corpus/tests_data/deflate_rgb8.tiff"
  , "tests/corpus/tests_data/baseline_rgb8.tiff"
  , "tests/corpus/tests_data/planar_lzw_rgb8.tiff"
  , "tests/corpus/tests_data/lzw-no-predictor.tiff"
  , "tests/corpus/generated/seed_00_u16_mono.tif"
  , "tests/corpus/generated/seed_01_f32.tif"
  , "tests/corpus/generated/seed_02_pred2_u16.tif"
  , "tests/corpus/generated/seed_03_pred3_f32.tif"
  , "tests/corpus/generated/seed_04_packed12.tif"
  , "tests/corpus/generated/seed_05_packed14.tif"
  , "tests/corpus/generated/seed_06_tiled_u8.tif"
  , "tests/corpus/generated/seed_07_bigtiff_u8.tif"
  , "tests/corpus/generated/seed_08_ljpeg16.dng"
  , "tests/corpus/generated/seed_09_lzw16.tif"
  , "tests/corpus/generated/seed_10_rgb8.tif"
  ]

end Diff