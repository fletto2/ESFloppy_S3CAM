// ESFloppy's current firmware version and a struct representing a header for ESFloppy firmware update files
#pragma once
#include <stddef.h>
#include <stdint.h>

#define FIRMWARE_VERSION "2.0.17"

// Firmware Changelog:
// 1.0 - Initial release
// 2.0 - Added DCD (HD20), SmartPort, and Disk II/III emulation
// 2.0.1 - S3 CAM web OTA validation, rollback guard, and status reporting
// 2.0.2 - S3 CAM Mac System 6 Control Panel web UI
// 2.0.3 - S3 CAM draggable System 6 UI, 50% gray desktop, 72dpi bitmap fonts
// 2.0.4 - S3 CAM bug fixes
// 2.0.5 - S3 CAM Sony mode: Mac disk-in polling no longer blocks Web UI jobs
// 2.0.6 - S3 CAM Web UI grays out MFM (720K, 1.44MB) images in Sony mode
// 2.0.7 - S3 CAM HD20 mode: Mac status polling no longer blocks Web UI jobs
// 2.0.8 - S3 CAM SD card pull and reinsert recovery, file list follows host eject and insert
// 2.0.9 - S3 CAM rebased on the public ESFloppy 2.0 source with the author's bug fixes
// 2.0.10 - S3 CAM board marker check on updates, web request origin checks, OTA confirm waits for WiFi
// 2.0.11 - S3 CAM web file guards catch FAT name aliases, WiFi file hidden, safe overwrite uploads, SD card loss and update fixes
// 2.0.12 - S3 CAM upload replace undone after a power loss or pulled card, no mount of an image being downloaded
// 2.0.13 - S3 CAM upload replace in one step that a power loss cannot split, chunked uploads refused, WiFi save and reconnect fixes
// 2.0.14 - S3 CAM upload recovery keeps everything after a read error, and never applies an upload reported as failed
// 2.0.15 - S3 CAM web rename and delete are safe against power cuts and card errors
// 2.0.16 - S3 CAM growing a full folder, WiFi save and update file removal are safe against power cuts
// 2.0.17 - S3 CAM smaller firmware: web page stored compressed, track encoder built for size

struct FirmwareUpdateHeader {
    char magicString[8]; // A magic string "ESFloppy" that identifies this as an ESFloppy firmware update file
    char versionString[8]; // The firmware version string for this update file
    uint32_t firmwareSize; // The size of the firmware binary in bytes
    uint32_t firmwareCRC; // A 32-bit CRC of the firmware binary
};

// Board marker. Each build carries exactly one of these strings in its app image,
// and the updaters only flash an image that holds the marker of the board they run on.
// Stock ESFloppy and S3 CAM update files share the header magic, file name and version
// scheme, so the header alone cannot tell them apart.
#define FW_BOARD_MARKER_PREFIX "ESFLOPPY-BOARD:"
#if defined(BOARD_S3CAM)
#define FW_BOARD_NAME "S3CAM"
// The S3 CAM's own update file name on the SD card root. It also reads /esfloppy_fw.bin
#define FW_UPDATE_FILE "/esfloppy_s3cam_fw.bin"
#define FW_UPDATE_BAD_FILE "/esfloppy_s3cam_fw.bad"
#else
#define FW_BOARD_NAME "ESFLOPPY"
#define FW_UPDATE_FILE "/esfloppy_fw.bin"
#define FW_UPDATE_BAD_FILE "/esfloppy_fw.bad"
#endif
#define FW_BOARD_MARKER FW_BOARD_MARKER_PREFIX FW_BOARD_NAME

// Defined once in SDTask.cpp. The string literal itself is only used there, so the image holds one copy
extern const char fwBoardMarker[sizeof(FW_BOARD_MARKER)];

// Streaming search for fwBoardMarker, terminating NUL included, over an app image fed in
// chunks of any size. The match state carries across chunks, so a marker split between
// two chunks is still found.
struct FwBoardMarkerScan {
    static const size_t kLen = sizeof(FW_BOARD_MARKER); // Includes the NUL
    uint8_t fail[sizeof(FW_BOARD_MARKER)];
    size_t matched;
    bool found;

    FwBoardMarkerScan() : matched(0), found(false) {
        // Knuth-Morris-Pratt failure table: fail[i] is the length of the longest proper
        // prefix of the marker that is also a suffix of its first i + 1 bytes
        fail[0] = 0;
        size_t k = 0;
        for (size_t i = 1; i < kLen; i++) {
            while (k > 0 && fwBoardMarker[i] != fwBoardMarker[k]) k = fail[k - 1];
            if (fwBoardMarker[i] == fwBoardMarker[k]) k++;
            fail[i] = (uint8_t)k;
        }
    }

    void feed(const uint8_t* data, size_t len) {
        for (size_t i = 0; i < len && !found; i++) {
            const char c = (char)data[i];
            while (matched > 0 && fwBoardMarker[matched] != c) matched = fail[matched - 1];
            if (fwBoardMarker[matched] == c) matched++;
            if (matched == kLen) found = true;
        }
    }
};
