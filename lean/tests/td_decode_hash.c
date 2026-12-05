#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "tinydng.h"

static uint64_t fnv1a(const uint8_t *p, size_t n) {
  uint64_t h = 1469598103934665603ULL;
  for (size_t i = 0; i < n; i++) { h ^= p[i]; h *= 1099511628211ULL; }
  return h;
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: %s file [image]\n", argv[0]); return 2; }
  size_t idx = argc > 2 ? (size_t)strtoul(argv[2], NULL, 10) : 0;
  FILE *f = fopen(argv[1], "rb");
  if (!f) { perror("fopen"); return 2; }
  fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
  uint8_t *buf = (uint8_t *)malloc((size_t)n);
  if (fread(buf, 1, (size_t)n, f) != (size_t)n) { perror("fread"); return 2; }
  fclose(f);
  tinydng_error err;
  tinydng_context *ctx = tinydng_context_create(NULL, &err); tinydng_document *doc = NULL;
  tinydng_status st = tinydng_open_memory(ctx, buf, (size_t)n, NULL, &doc, &err);
  if (st != TINYDNG_OK) { fprintf(stderr, "open: %d %s\n", (int)st, err.message); return 1; }
  tinydng_decode_options opts; memset(&opts, 0, sizeof(opts));
  opts.num_threads = 1;
  tinydng_pixels px; memset(&px, 0, sizeof(px));
  st = tinydng_decode_image(ctx, doc, idx, &opts, &px, &err);
  if (st != TINYDNG_OK) { fprintf(stderr, "decode: %d %s\n", (int)st, err.message); return 1; }
  printf("%ux%u spp=%u bps=%u sfmt=%u size=%zu hash=%016llx\n",
         px.width, px.height, px.samples_per_pixel, px.bits_per_sample,
         px.sample_format, px.size, (unsigned long long)fnv1a(px.data, px.size));
  tinydng_pixels_free(ctx, &px);
  tinydng_document_destroy(ctx, doc);
  tinydng_context_destroy(ctx);
  free(buf);
  return 0;
}
