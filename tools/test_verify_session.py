import subprocess
import unittest
from unittest.mock import patch

import verify_session as runner


class ReplayTests(unittest.TestCase):
    def test_batches_cover_each_root_once_in_input_order(self):
        files = [runner.ROOT / f'{i}.zp' for i in range(23)]
        for jobs in (1, 3):
            with patch.object(runner, 'session') as session:
                session.side_effect = lambda gvn, group: {p.name: (1, 'P') for p in group}
                result = runner.replay(True, files, jobs)
                self.assertEqual(list(result), [p.name for p in files])
                batches = [call.args[1] for call in session.call_args_list]
                self.assertTrue(all(call.args[0] for call in session.call_args_list))
                self.assertCountEqual([p for batch in batches for p in batch], files)
                if jobs == 1:
                    self.assertEqual(batches, [files])
                else:
                    self.assertGreater(len(batches), 1)

    def test_rejects_bad_output_even_if_worker_exits_successfully(self):
        row = 'a.zp\t1\tP\n'
        for output in ['', row * 2, row + 'b.zp\t1\tQ\n', 'a.zp\t1\t\n']:
            with self.subTest(output=output), patch.object(runner.subprocess, 'run') as run:
                run.return_value = subprocess.CompletedProcess([], 0, output, '')
                with self.assertRaises(SystemExit):
                    runner.session(True, [runner.ROOT / 'a.zp'])

    def test_worker_failure_propagates(self):
        with patch.object(runner.subprocess, 'run') as run:
            run.return_value = subprocess.CompletedProcess([], 1, '', 'rejected proof')
            with self.assertRaisesRegex(SystemExit, 'rejected proof'):
                runner.replay(False, [runner.ROOT / 'a.zp', runner.ROOT / 'b.zp'], 2)

    def test_invalid_jobs_rejected_before_build(self):
        with patch('sys.argv', ['replay_all.py', '-j0']), patch('sys.stderr'), \
                patch.object(runner.subprocess, 'run') as run:
            with self.assertRaises(SystemExit) as error:
                runner.main()
            self.assertEqual(error.exception.code, 2)
            run.assert_not_called()
