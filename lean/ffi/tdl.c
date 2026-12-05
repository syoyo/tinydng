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

static uint64_t td_fnv1a(const uint8_t *p, size_t n) {
  uint64_t h = 1469598103934665603ULL;
  size_t i;
  for (i = 0; i < n; i++) {
    h ^= (uint64_t)p[i];
    h *= 1099511628211ULL;
  }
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
