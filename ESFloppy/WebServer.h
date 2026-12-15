#pragma once

#include "board.h"

#if HAS_WIFI

#include <Arduino.h>
#include "types.h"

void webServerStart(SdTaskParams* params);
void webServerPoll(bool drivesIdle);
void webServerCloseUpload();
void webServerRecoverUpload();
bool webServerIsStaConnected();
bool webServerWifiConfigured();
bool webServerStaHasIp(char* ipOut, size_t ipOutSize);
bool webServerIsRunning();
void webLog(const char* fmt, ...);
void webLogRaw(const char* msg);

#endif // HAS_WIFI
