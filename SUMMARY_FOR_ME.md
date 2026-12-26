# 조화 직사각형 포장 요약

모든 양의 정수 $n$에 대해 변의 길이가 $1/n$과 $1/(n+1)$인 직사각형을 한 장씩 단위 정사각형에 넣을 수 있다. 내부는 쌍마다 겹치지 않으며 남는 부분의 넓이는 0이다.

- [한국어 논문](output/pdf/packing_ko.pdf) · [영어 논문](output/pdf/packing_en.pdf) · [TeX 원고](manuscript/round20/) · [그림과 풀이](README.md)
- [순수 Lean 증명](pure30/receipts/Answer.lean)은 [표준 세 공리](pure30/receipts/P30Answer.log)만 사용한다. [증명 해설](pure30/METHOD_KO.md)과 [커널 재검사 기록](pure30/receipts/replay.log)을 볼 수 있다.
- 루트에서 Python 3.11 이상으로 `python -B verify.py`를 실행하면 저장된 기록과 파일을 대조한다. [새 빌드](pure30/README_KO.md)는 수치 소스 48개를 먼저 생성한다. 기준 환경에서 복원은 3분 29초, 원래 두 정리까지 빌드는 19분 13초가 걸렸다.
- [기존 Lean 증명](lean/README_KO.md)은 유한 판정 한 건에 `native_decide`를 사용한다. 두 증명의 소스와 실행 기록은 각각 보존되어 있다.
