# 조화 직사각형 포장 저장소 안내

## 정리와 읽는 순서

1. [한국어 안내](README.md)와 [English overview](README.en.md)에서 정리와 검증 범위를 확인한다. [논문](output/pdf/packing_ko.pdf)과 [Markdown 풀이](SOLUTION_KO.md)는 수학적 논증의 배경을 설명한다.
2. [문제 정의](lean/HarmonicPacking.lean)에서 내부 인덱스 `k`는 실제 번호 `k+1`을 나타낸다. [기하학적 표현](lean/HR/Geometry.lean)은 번호를 1부터 세고, 닫힌 직사각형의 포함과 내부의 서로소성, 남은 부분의 측도 0을 명시한다.
3. [순수 Lean 증명 해설](pure30/METHOD_KO.md)과 [마지막 단계](pure30/receipts/Answer.lean)를 읽는다. [절단표](lean/P30/Close.lean), [부하 조건](lean/P30/Roll.lean), [재배열](lean/P30/Matrix.lean)을 [Assembly](lean/P30/Assembly.lean)에서 합친다. [Complete](lean/P30/Complete.lean)와 [Finish](lean/P30/Finish.lean)가 실제 분할에서 [시작 조건](lean/HR/Seed.lean)을 얻는다.
4. [무한 확장](lean/HR/Extension.lean)과 [콤팩트성](lean/HR/Limit.lean)으로 모든 번호에 동시에 맞는 배치를 얻는다. [별도 적용](lean/P30/Angle.lean)은 위치와 회전각을 쓰는 명제까지 다룬다.
5. [재현 안내](pure30/README_KO.md), [빌드 기록](pure30/receipts/run.json), [두 정리의 공리](pure30/receipts/P30Answer.log), [독립 커널 재검사](pure30/receipts/replay.log)를 함께 확인한다. 두 정리와 회전각 명제 모두 표준 세 공리만 사용한다.

## 검증 경로

루트에서 Python 3.11 이상으로 `python -B verify.py`를 실행하면 공개 파일과 기록을 대조한다. 대형 수치 입력을 만들거나 Lean을 실행하지 않는다. [최종 적용 열람본](pure30/receipts/Answer.lean)의 해시도 이번 빌드의 실제 입력과 대조한다.

순수 Lean 빌드는 `lake exe cache get` → `python -B -X utf8 pure30/reconstruct.py` → `python -B -X utf8 pure30/build.py --packages .lake/packages --jobs 5` 순서로 실행한다. `--packages`로 독립 저장소의 의존성 위치를 지정한다. 복원 도중에는 충분한 디스크 공간이 필요하다. 생성 후 `python -B -X utf8 pure30/audit.py recorded`로 원본 해시와 보관 기록을 비교할 수 있다. 새 빌드의 독립 재검사는 [상세 안내](pure30/README_KO.md)를 따른다.

- [논문](verification/round20/README.md)은 112비트 구간과 격자 771개를 사용한다. [기존 Lean 증명](lean/README_KO.md)은 80비트 구간과 격자 772개를 사용한다. 순수 Lean 증명은 [별도의 절단표와 비용 상계](pure30/METHOD_KO.md)를 사용한다. 세 배치의 집계값을 서로 바꾸어 쓰지 않는다.
- [기존 계산 정리](lean/HR/Evaluated.lean)만 `native_decide`로 유한 판정 한 건을 처리한다. 이 경로의 [최종 정리](lean/HR/Solved.lean)는 그 계산 공리에 의존한다. 기존 증명의 전체 실행 명령은 `python -B lean/verify.py build`다. 순수 Lean 증명과 같은 정리 이름을 사용하므로 별도로 빌드한다.

## 유지보수

- `.lake/`, `lean/build/`, `lean/P30/Evidence/`, `pure30/raw/`, `temp/`는 생성 경로다. 일반적인 탐색에서는 큰 수치표를 열 필요가 없다.
- [수치 소스 해시](pure30/evidence.sha256)와 [원시 표 해시](pure30/raw.sha256)는 복원 결과를 식별한다. [배포 해시 목록](SHA256SUMS.txt)은 자기 자신을 제외한 공개 파일에 대한 버전 대조용이다.
- 소스와 기록은 줄바꿈을 포함한 바이트 단위로 고정한다. 코드나 증명 입력을 바꾸면 예전 기록의 적용 범위를 유지하고 변경된 부분에 대한 새 실행 근거를 구분해 남긴다.
