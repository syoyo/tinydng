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
  -- LJPEG coverage (`gen_v3_corpus <dir> lj`): Annex-H selectors 1..7,
  -- 2..4 interleaved components, noise, restart markers, padded edge tiles.
  , "tests/corpus/ljpeg/seed_00_lj_pred1.dng"
  , "tests/corpus/ljpeg/seed_01_lj_pred2.dng"
  , "tests/corpus/ljpeg/seed_02_lj_pred3.dng"
  , "tests/corpus/ljpeg/seed_03_lj_pred4.dng"
  , "tests/corpus/ljpeg/seed_04_lj_pred5.dng"
  , "tests/corpus/ljpeg/seed_05_lj_pred6.dng"
  , "tests/corpus/ljpeg/seed_06_lj_pred7.dng"
  , "tests/corpus/ljpeg/seed_07_lj_spp2.dng"
  , "tests/corpus/ljpeg/seed_08_lj_spp3.dng"
  , "tests/corpus/ljpeg/seed_09_lj_spp4.dng"
  , "tests/corpus/ljpeg/seed_10_lj_noise.dng"
  , "tests/corpus/ljpeg/seed_11_lj_noise_pred6.dng"
  , "tests/corpus/ljpeg/seed_12_lj_restart.dng"
  , "tests/corpus/ljpeg/seed_13_lj_tiled.dng"
  , "tests/corpus/ljpeg/seed_14_lj_tiled_spp2.dng"
  ]

end Diff