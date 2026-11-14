"""Offline narration checks: configuration, request binding, and engine defaults."""
import base64
import importlib.util
import json
from pathlib import Path
import types
import unittest
from unittest.mock import Mock, mock_open, patch


_SOURCE = Path(__file__).resolve().parents[1] / "tileviz" / "narrate.py"
_SPEC = importlib.util.spec_from_file_location("narration_under_test", _SOURCE)
narration = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(narration)


class NarrationTests(unittest.TestCase):
    def test_missing_configuration_never_reads_files_or_sends_requests(self):
        cases = ({}, {"VOLC_TOKEN": "test-token"},
                 {"VOLC_APPID": "test-app"},
                 {"VOLC_TOKEN": " ", "VOLC_APPID": "test-app"})
        for env in cases:
            with self.subTest(keys=tuple(env)), \
                    patch.dict("os.environ", env, clear=True), \
                    patch("urllib.request.urlopen") as request, \
                    patch("builtins.open") as opened:
                with self.assertRaisesRegex(RuntimeError, "VOLC_(TOKEN|APPID)"):
                    narration.tts("example", "sample.mp3", engine="volc")
                request.assert_not_called()
                opened.assert_not_called()

    def test_configured_request_uses_supplied_account_and_token(self):
        response = Mock()
        response.read.return_value = json.dumps({
            "code": 3000, "data": base64.b64encode(b"sample-audio").decode()
        }).encode()
        with patch.dict("os.environ", {"VOLC_TOKEN": "test-token",
                                      "VOLC_APPID": "test-app"}, clear=True), \
                patch("urllib.request.urlopen", return_value=response) as request, \
                patch("builtins.open", mock_open()) as opened:
            self.assertEqual(narration.tts("example", "sample.mp3", engine="volc"),
                             "sample.mp3")
            req = request.call_args.args[0]
            body = json.loads(req.data)
            self.assertEqual(body["app"], {"appid": "test-app", "token": "test-token",
                                           "cluster": "volcano_tts"})
            self.assertEqual(req.get_header("Authorization"), "Bearer;test-token")
            self.assertEqual(body["audio"]["voice_type"], narration.VOLC_DEFAULT_VOICE)
            self.assertEqual(body["request"]["text"], "example")
            opened.assert_called_once_with("sample.mp3", "wb")
            opened().write.assert_called_once_with(b"sample-audio")

    def test_default_edge_engine_preserves_voice_rate_and_word_boundaries(self):
        class Communication:
            async def stream(self):
                yield {"type": "audio", "data": b"sample-audio"}
                yield {"type": "WordBoundary", "offset": 10000000,
                       "duration": 5000000, "text": "example"}

        communicate = Mock(return_value=Communication())
        with patch.dict("os.environ", {}, clear=True), \
                patch.dict("sys.modules", {"edge_tts": types.SimpleNamespace(
                    Communicate=communicate)}), \
                patch("urllib.request.urlopen") as request, \
                patch("builtins.open", mock_open()) as opened:
            self.assertEqual(narration.tts("example", "sample.mp3"), "sample.mp3")
            communicate.assert_called_once_with(
                "example", narration.DEFAULT_VOICE, rate="-6%", boundary="WordBoundary")
            opened().write.assert_any_call(b"sample-audio")
            self.assertIn(("sample.mp3.words.json", "w"),
                          [call.args for call in opened.call_args_list])
            request.assert_not_called()

    def test_say_engine_preserves_local_commands(self):
        with patch.dict("os.environ", {}, clear=True), \
                patch.object(narration.subprocess, "run") as run, \
                patch.object(narration.os, "remove") as remove, \
                patch("urllib.request.urlopen") as request:
            self.assertEqual(narration.tts("example", "sample.mp3", engine="say"),
                             "sample.mp3")
            self.assertEqual(run.call_args_list[0].args[0],
                             ["say", "-v", "Daniel", "-o", "sample.aiff", "example"])
            self.assertEqual(run.call_args_list[1].args[0],
                             ["ffmpeg", "-y", "-v", "error", "-i", "sample.aiff", "sample.mp3"])
            remove.assert_called_once_with("sample.aiff")
            request.assert_not_called()


if __name__ == "__main__":
    unittest.main()
