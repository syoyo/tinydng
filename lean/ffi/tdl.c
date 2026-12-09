/* Differential oracle for the Lean model.
 *
 * The harness is single-threaded: tdl_probe decodes one image through
 * tinydng v3 and caches the scalar results for the getters below. Keeping the
 * ABI to scalars avoids depending on Lean object layouts beyond String/ByteArray.
 */
#include <lean/lean.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "tinydng.h"

static uint32_t g_status;
static uint32_t g_open_status;
static uint32_t g_decode_status;
static uint64_t g_hash;
static uint64_t g_size;
static uint32_t g_width;
static uint32_t g_height;
static uint32_t g_spp;
static uint32_t g_bps;
static uint32_t g_image_count;
static uint32_t g_compression;
static uint32_t g_sample_format;
static uint32_t g_planar;
static uint32_t g_predictor;
static uint32_t g_rows_per_strip;
static uint32_t g_tile_width;
static uint32_t g_tile_length;
static uint32_t g_segment_count;
static uint32_t g_orientation;
static uint64_t g_meta_hash;

static uint64_t td_fnv1a(const uint8_t *p, size_t n) {
  uint64_t h = 1469598103934665603ULL;
  size_t i;
  for (i = 0; i < n; i++) {
    h ^= (uint64_t)p[i];
    h *= 1099511628211ULL;
  }
  return h;
}

static uint64_t td_fnv1a_u64(uint64_t h, uint64_t v) {
  size_t i;
  for (i = 0; i < 8; i++) {
    h ^= (uint64_t)((v >> (i * 8)) & 0xffu);
    h *= 1099511628211ULL;
  }
  return h;
}

static uint64_t td_fnv1a_f32bits(uint64_t h, float f) {
  uint32_t u = 0;
  memcpy(&u, &f, sizeof(u));
  return td_fnv1a_u64(h, (uint64_t)u);
}

static uint64_t td_meta_hash(const tinydng_image_info *img) {
  uint64_t h = 1469598103934665603ULL;
  size_t i;
  h = td_fnv1a_u64(h, img->width);
  h = td_fnv1a_u64(h, img->height);
  h = td_fnv1a_u64(h, img->samples_per_pixel);
  h = td_fnv1a_u64(h, img->bits_per_sample);
  h = td_fnv1a_u64(h, img->bits_per_sample_decoded);
  h = td_fnv1a_u64(h, img->compression);
  h = td_fnv1a_u64(h, img->sample_format);
  h = td_fnv1a_u64(h, img->planar_configuration);
  h = td_fnv1a_u64(h, img->predictor);
  h = td_fnv1a_u64(h, img->rows_per_strip);
  h = td_fnv1a_u64(h, img->tile_width);
  h = td_fnv1a_u64(h, img->tile_length);
  h = td_fnv1a_u64(h, (uint64_t)img->segment_count);
  h = td_fnv1a_u64(h, img->exif.orientation);
  h = td_fnv1a_u64(h, img->cfa.pattern_dim[0]);
  h = td_fnv1a_u64(h, img->cfa.pattern_dim[1]);
  h = td_fnv1a_u64(h, img->cfa.pattern_size);
  h = td_fnv1a_u64(h, img->cfa.plane_color_count);
  h = td_fnv1a_u64(h, (uint64_t)img->cfa.layout);
  for (i = 0; i < 16; i++) h = td_fnv1a_u64(h, img->cfa.pattern[i]);
  h = td_fnv1a_u64(h, img->raw.black_level_present);
  h = td_fnv1a_u64(h, img->raw.white_level_present);
  for (i = 0; i < 4; i++) h = td_fnv1a_u64(h, (uint64_t)(int64_t)img->raw.black_level[i]);
  for (i = 0; i < 4; i++) h = td_fnv1a_u64(h, (uint64_t)(int64_t)img->raw.white_level[i]);
  h = td_fnv1a_u64(h, img->raw.color_matrix_present);
  h = td_fnv1a_u64(h, img->raw.camera_calibration_present);
  h = td_fnv1a_u64(h, img->raw.has_dng_version);
  for (i = 0; i < 4; i++) h = td_fnv1a_u64(h, img->raw.dng_version[i]);
  h = td_fnv1a_u64(h, img->raw.has_active_area);
  for (i = 0; i < 4; i++) h = td_fnv1a_u64(h, img->raw.active_area[i]);
  h = td_fnv1a_u64(h, img->raw.has_default_black_render);
  h = td_fnv1a_u64(h, img->raw.default_black_render);
  h = td_fnv1a_u64(h, img->raw.calibration_illuminant1);
  h = td_fnv1a_u64(h, img->raw.calibration_illuminant2);
  h = td_fnv1a_u64(h, img->raw.has_analog_balance);
  h = td_fnv1a_u64(h, img->raw.has_as_shot_neutral);
  h = td_fnv1a_u64(h, img->raw.profile_tone_curve_count);
  h = td_fnv1a_u64(h, img->raw.noise_profile_count);
  h = td_fnv1a_u64(h, img->raw.has_cr2_slices);
  for (i = 0; i < 3; i++) h = td_fnv1a_u64(h, img->raw.cr2_slices[i]);
  h = td_fnv1a_u64(h, (uint64_t)(int64_t)img->raw.profile_embed_policy);
  return h;
}

LEAN_EXPORT uint32_t tdl_probe(b_lean_obj_arg path_obj, uint32_t image_idx) {
  const char *path = lean_string_cstr(path_obj);
  tinydng_error err;
  tinydng_context *ctx = NULL;
  tinydng_document *doc = NULL;
  tinydng_decode_options opts;
  tinydng_pixels px;
  tinydng_status st;
  const tinydng_image_info *img;

  g_status = (uint32_t)TINYDNG_E_INTERNAL;
  g_open_status = (uint32_t)TINYDNG_E_INTERNAL;
  g_decode_status = (uint32_t)TINYDNG_E_INTERNAL;
  g_hash = 0;
  g_size = 0;
  g_width = 0;
  g_height = 0;
  g_spp = 0;
  g_bps = 0;
  g_image_count = 0;
  g_compression = 0;
  g_sample_format = 0;
  g_planar = 0;
  g_predictor = 0;
  g_rows_per_strip = 0;
  g_tile_width = 0;
  g_tile_length = 0;
  g_segment_count = 0;
  g_orientation = 0;
  g_meta_hash = 0;

  memset(&err, 0, sizeof(err));
  memset(&opts, 0, sizeof(opts));
  memset(&px, 0, sizeof(px));
  opts.num_threads = 1;

  ctx = tinydng_context_create(NULL, &err);
  if (!ctx) {
    g_status = (uint32_t)err.status;
    return g_status;
  }
  st = tinydng_open_file(ctx, path, NULL, &doc, &err);
  g_open_status = (uint32_t)st;
  if (st != TINYDNG_OK || !doc) {
    g_status = (uint32_t)st;
    tinydng_context_destroy(ctx);
    return g_status;
  }
  g_image_count = (uint32_t)tinydng_image_count(doc);
  img = tinydng_image_get(doc, (size_t)image_idx);
  if (img) {
    g_compression = img->compression;
    g_sample_format = img->sample_format;
    g_planar = img->planar_configuration;
    g_predictor = img->predictor;
    g_rows_per_strip = img->rows_per_strip;
    g_tile_width = img->tile_width;
    g_tile_length = img->tile_length;
    g_segment_count = (uint32_t)img->segment_count;
    g_orientation = img->exif.orientation;
    g_meta_hash = td_meta_hash(img);
  }
  st = tinydng_decode_image(ctx, doc, (size_t)image_idx, &opts, &px, &err);
  g_decode_status = (uint32_t)st;
  if (st != TINYDNG_OK) {
    g_status = (uint32_t)st;
    tinydng_document_destroy(ctx, doc);
    tinydng_context_destroy(ctx);
    return g_status;
  }

  g_status = (uint32_t)TINYDNG_OK;
  g_width = px.width;
  g_height = px.height;
  g_spp = (uint32_t)px.samples_per_pixel;
  g_bps = (uint32_t)px.bits_per_sample;
  g_size = (uint64_t)px.size;
  g_hash = td_fnv1a(px.data, px.size);

  tinydng_pixels_free(ctx, &px);
  tinydng_document_destroy(ctx, doc);
  tinydng_context_destroy(ctx);
  return g_status;
}

LEAN_EXPORT uint32_t tdl_open_status(uint32_t token) { (void)token; return g_open_status; }
LEAN_EXPORT uint32_t tdl_decode_status(uint32_t token) { (void)token; return g_decode_status; }
LEAN_EXPORT uint64_t tdl_hash(uint32_t token) { (void)token; return g_hash; }
LEAN_EXPORT uint64_t tdl_size(uint32_t token) { (void)token; return g_size; }
LEAN_EXPORT uint32_t tdl_width(uint32_t token) { (void)token; return g_width; }
LEAN_EXPORT uint32_t tdl_height(uint32_t token) { (void)token; return g_height; }
LEAN_EXPORT uint32_t tdl_spp(uint32_t token) { (void)token; return g_spp; }
LEAN_EXPORT uint32_t tdl_bps(uint32_t token) { (void)token; return g_bps; }
LEAN_EXPORT uint32_t tdl_image_count(uint32_t token) { (void)token; return g_image_count; }
LEAN_EXPORT uint32_t tdl_compression(uint32_t token) { (void)token; return g_compression; }
LEAN_EXPORT uint32_t tdl_sample_format(uint32_t token) { (void)token; return g_sample_format; }
LEAN_EXPORT uint32_t tdl_planar(uint32_t token) { (void)token; return g_planar; }
LEAN_EXPORT uint32_t tdl_predictor(uint32_t token) { (void)token; return g_predictor; }
LEAN_EXPORT uint32_t tdl_rows_per_strip(uint32_t token) { (void)token; return g_rows_per_strip; }
LEAN_EXPORT uint32_t tdl_tile_width(uint32_t token) { (void)token; return g_tile_width; }
LEAN_EXPORT uint32_t tdl_tile_length(uint32_t token) { (void)token; return g_tile_length; }
LEAN_EXPORT uint32_t tdl_segment_count(uint32_t token) { (void)token; return g_segment_count; }
LEAN_EXPORT uint32_t tdl_orientation(uint32_t token) { (void)token; return g_orientation; }
LEAN_EXPORT uint64_t tdl_meta_hash(uint32_t token) { (void)token; return g_meta_hash; }

/* ---- region decode probe: tinydng_decode_region over one window ---- */
static uint64_t g_rhash;
static uint64_t g_rsize;

LEAN_EXPORT uint32_t tdl_probe_region(b_lean_obj_arg path_obj, uint32_t image_idx,
                                      uint32_t x, uint32_t y, uint32_t w,
                                      uint32_t h) {
  const char *path = lean_string_cstr(path_obj);
  tinydng_error err;
  tinydng_context *ctx = NULL;
  tinydng_document *doc = NULL;
  tinydng_decode_options opts;
  tinydng_pixels px;
  tinydng_status st;

  g_rhash = 0;
  g_rsize = 0;
  memset(&err, 0, sizeof(err));
  memset(&opts, 0, sizeof(opts));
  memset(&px, 0, sizeof(px));
  opts.num_threads = 1;
  ctx = tinydng_context_create(NULL, &err);
  if (!ctx) return (uint32_t)err.status;
  st = tinydng_open_file(ctx, path, NULL, &doc, &err);
  if (st != TINYDNG_OK || !doc) {
    tinydng_context_destroy(ctx);
    return (uint32_t)st;
  }
  st = tinydng_decode_region(ctx, doc, (size_t)image_idx, x, y, w, h, &opts, &px, &err);
  if (st == TINYDNG_OK) {
    g_rsize = (uint64_t)px.size;
    g_rhash = td_fnv1a(px.data, px.size);
    tinydng_pixels_free(ctx, &px);
  }
  tinydng_document_destroy(ctx, doc);
  tinydng_context_destroy(ctx);
  return (uint32_t)st;
}

LEAN_EXPORT uint64_t tdl_rhash(uint32_t token) { (void)token; return g_rhash; }
LEAN_EXPORT uint64_t tdl_rsize(uint32_t token) { (void)token; return g_rsize; }
