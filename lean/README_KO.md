# 조화 직사각형 포장의 기존 Lean 증명

이 문서는 2026년 12월 12일 공개한 `HR.Solved`와 그 실행 기록을 다룬다. [순수 Lean 증명](../pure30/README_KO.md)은 같은 두 결론을 표준 세 공리만으로 증명하며 [별도 빌드](../README.md)로 재현한다. 아래의 네이티브 계산과 소요 시간은 기존 증명에만 해당한다.

## 2026-12-12 검증 결과

기존 명제와 기하학적 명제 모두 별도의 전제 없이 Lean에서 통과했다. 8,589,934,591장까지의 유한 판정 한 건에서만 `native_decide`를 사용했다. 무한 확장, 검사기의 정확성, 원래 명제와 기하학적 명제의 동치는 표준 세 공리로 증명했다.

| 확인한 대상 | 결과와 파일 |
|---|---|
| 두 최종 정리 | [HR/Solved.lean](HR/Solved.lean) · [타입과 공리 출력](receipts/final_theorems.log) |
| 표준 공리 부분 | [81개 모듈의 공리 검사](receipts/Conclusion-axioms.txt) · [커널 검사](receipts/Conclusion-kernel.txt) |
| 유한 판정 | [실행 기록](receipts/evaluation.json) · [Lean 출력](receipts/proof.log). 16,013초, 종료 코드 0 |
| 실제 기하학적 의미 | [동치 정리](HR/Geometry.lean) · [공리 검사](receipts/Geometry-axioms.txt) |
| 전체 증명 | [공리 의존성](receipts/Solved-axioms.txt) · [커널 검사](receipts/Solved-kernel.txt) · [모듈별 해시](receipts/Solved.json) |

86개 모듈의 선언 3,208개 중 정리 선언은 1,966개다. 커널에서 논리 선언 3,189개를 재검사했고 나머지 19개는 원본 함수와 이름·타입·우주 매개변수가 대응하는 컴파일용 재귀 정의다. 전체 검사에서 추가 공리는 위의 유한 판정 한 건으로 한정됐다.

이 기록은 로컬에서 실행한 Lean 검증 결과다. 외부 동료심사나 학술적 최초성은 확인하지 않았다.

## 무엇을 증명하는가

기존 [HarmonicPacking.lean](HarmonicPacking.lean)의 정의를 그대로 사용했다. 인덱스 `k`는 0부터 시작하고 원래 번호는 `n = k + 1`이다. 모든 번호에 대해 한 위치와 회전 여부를 동시에 선택하고, 두 직사각형이 서로 다른 경우 네 분리 부등식 중 하나가 성립하는 것이 목표다.

[HR/Solved.lean](HR/Solved.lean)에 두 최종 정리가 있다.

- `HarmonicPacking.unit_square_packing : HarmonicPacking.UnitSquareQuestion`은 기존 파일의 원명제다.
- `HarmonicPacking.one_based_packing : HarmonicPacking.GeometricConclusion`은 n ≥ 1을 직접 쓰는 표현이다. 가로와 세로가 1/n, 1/(n+1) 중 한 순서이고 닫힌 직사각형이 모두 단위 정사각형 안에 있으며, 내부는 쌍마다 서로소다. 내부들의 합집합을 제외하고 남은 집합의 르베그 넓이는 0이다.

[좌표 조건과 기하 조건의 동치](HR/Geometry.lean)는 양방향으로 증명했다. 경계 접촉을 허용한다. 모든 점이 덮인다는 결론은 필요하지 않다.

## 신뢰 범위

[HR/Conclusion.lean](HR/Conclusion.lean)의 `HR.of_checkInstance`는 구체적인 닫힌 불리언 식 하나를 전제로 원명제를 도출한다. 이 모듈과 기하학적 동치의 공리 의존성은 `propext`, `Classical.choice`, `Quot.sound` 범위 안이다. 내부적으로 격자 후보를 어떻게 찾았는지는 가정하지 않는다.

[HR/Evaluated.lean](HR/Evaluated.lean)에 한 번 사용한 `native_decide`가 이 불리언 식을 실제로 평가한다. Lean 4.35가 계산 결과에 대한 공리 하나를 생성한다. 따라서 두 최종 정리에는 이 한 건에 한해 Lean 컴파일러와 런타임에 대한 신뢰도 들어간다. 검증기 코드에 외부 함수로 C++ 결과를 돌려주는 경로는 없다. [순수 진입점](HR/Runtime.lean)에는 Lean 계산 모듈과 구체 입력만 들어간다.

생성된 추가 공리의 전체 이름은 `HR.Fixed.schedule_accepted._native.native_decide.ax_1`이다. Lean이 출력한 그 타입은 아래와 같다.

```lean
decide (HR.Fixed.checkSchedule HR.Fixed.Witness.commands = true) = true
```

이 공리를 사용하는 정리는 `HR.Fixed.schedule_accepted`와 두 최종 정리뿐이다. 계산에 성공하면 시작 조건이 성립하는 이유는 [정확성 증명](HR/FrameProof.lean)에 있고, 시작 조건에서 모든 번호로 넘어가는 이유는 [확장 정리](HR/Extension.lean)에 있다. 이 두 단계 모두 계산 공리에 의존하지 않는다.

## 논증 읽는 순서

| 단계 | 실제 모듈과 내용 |
|---|---|
| 목표와 배치 | [HarmonicPacking](HarmonicPacking.lean), [Shape](HR/Shape.lean), [Cuts](HR/Cuts.lean), [Partition](HR/Partition.lean). 회전을 포함한 실제 좌표로 분리와 포함을 유지한다. Part가 배치 변환과 넓이 등식을 함께 전달한다. |
| 최초 1,999장 | [StartCore](HR/StartCore.lean), [Start](HR/Start.lean). 공통분모로 절단하고 번호와 남은 1,888개 직사각형까지 커널에서 직접 확인한다. |
| 유한 기하 | [Grid](HR/Grid.lean), [GridPacking](HR/GridPacking.lean), [GridFixedFast](HR/GridFixedFast.lean), [GridStep](HR/GridStep.lean), [ScanProof](HR/ScanProof.lean). 이미 놓인 번호와 보류된 번호의 합이 정확히 초기 번호 구간이다. 격자는 한꺼번에 모든 빈칸을 저장하지 않고 행별로 처리한다. |
| 시작 조건 | [Terminal](HR/Terminal.lean), [Ledger](HR/Ledger.lean), [FrameProof](HR/FrameProof.lean), [Instance](HR/Instance.lean)에서 [Seed](HR/Seed.lean)로 간다. 일반 행으로 확인할 수 없는 빈칸도 보조 조각의 비용에 포함한다. |
| 두 단계 배정 | [Rounding](HR/Rounding.lean), [First](HR/First.lean), [RoundingSecond](HR/RoundingSecond.lean), [RoundingAdvance](HR/RoundingAdvance.lean). 같은 크기인 행이나 칸도 각각 한 번씩 센다. |
| 창별 비용 | [Account](HR/Account.lean), [SpectrumTable](HR/SpectrumTable.lean), [SpectrumAccount](HR/SpectrumAccount.lean), [SpectrumGaps](HR/SpectrumGaps.lean). 보류된 배정과 기본 배정의 차이까지 추적해 새 틈의 부하를 0.84 이하로 제한한다. |
| 끝조각 처리 | [EndAverage](HR/EndAverage.lean), [EndAverageQuad](HR/EndAverageQuad.lean), [EndAverageBatch](HR/EndAverageBatch.lean), [EndAverageFunds](HR/EndAverageFunds.lean), [SplitErrorFunds](HR/SplitErrorFunds.lean). 한 조각에서 나온 미래 비용을 잠재량으로 지불한다. |
| 저장소와 귀납 | [ReservoirPack](HR/ReservoirPack.lean), [ReservoirRows](HR/ReservoirRows.lean), [Book](HR/Book.lean), [PhysicalBase](HR/PhysicalBase.lean), [Physical](HR/Physical.lean). 열을 모두 쓰고도 놓지 못한 타일이 있다면 남은 넓이에 대한 두 부등식이 모순이다. |
| 무한 배치 | [Extension](HR/Extension.lean)에서 임의의 유한 초기 구간을 얻는다. [Limit](HR/Limit.lean)은 콤팩트성으로 하나의 무한 배치를 도출한다. |
| 실제 집합 | [Realization](HR/Realization.lean), [Geometry](HR/Geometry.lean). 닫힌 상자의 위상적 내부를 계산하며, 넓이의 망원합과 가산가법성으로 여집합의 영넓이를 얻는다. |

## 유한 계산을 확인하는 방법

원고와 이 구현의 유한 입력은 같은 충분조건을 사용한다. 타일 번호 1부터 8,589,934,591까지를 놓은 뒤 처음 남는 미사용 번호는 M = 2³³이고 J = 45,000이다. [HR/Seed.lean](HR/Seed.lean)에서 남은 저장소의 두 변과 넓이, 일반 행의 높이, 창별 최대 부하 0.87, 끝조각 긴 변과 짧은 변 예산 0.010과 0.006을 동시에 요구한다.

### 계산 데이터가 원고와 다른 이유

원고 제9절의 C++ 계산은 2¹¹² 배율로 구간을 기록했다. 이 Lean 계산은 다음과 같이 다른 유한 증인을 고른다. 원고와 이 구현의 개별 구간 합계를 서로 대입해서는 안 된다.

1. [CoreRect](HR/CoreRect.lean)는 2⁸⁰ 배율의 정수 구간을 사용한다. 숫자는 무제한 자연수 `Nat`이다. 나눗셈을 작은 두 부분으로 계산한 결과가 정확히 같은 몫이라는 사실은 [Fixed](HR/Fixed.lean)의 `units_eq`에서 증명한다.
2. [Scan](HR/Scan.lean)의 여유 폭은 먼저 몫과 나머지를 구해 두 항을 더한다. 절단을 고르는 데만 쓰는 수치다. 매 배치가 실제로 들어간다는 결론은 별도 부등식 검사에서 얻는다.
3. [Witness](HR/Witness.lean)는 격자 772개의 종료 번호, 행·열 수, 여유 폭과 보조 계수를 담는다. 탐색 프로그램이 만든 좌표나 판정을 전제로 사용하지 않는다.
4. [Tally](HR/Tally.lean)는 155521번 높이 구간에 해당하는 빈칸 전부를 보조 조각으로 분류한다. 이 조각들은 일반 행 부하에서 빠지고 긴 변과 짧은 변 비용에 각각 들어간다. 비용을 버리거나 면적을 잘라내지 않는다.
5. 합계는 각 항을 2⁻⁶⁴ 단위로 올림한 뒤 더한다. [Ledger](HR/Ledger.lean)의 `up_bound`와 `Credit.put`이 실제 비용의 상계 및 분할의 보존을 증명한다. [FrameProof](HR/FrameProof.lean)의 `replay_sound`는 최초 절단 증명이 주어졌을 때 임의의 후보와 계수에 대해 검사 성공으로 시작 조건을 얻는 정리다.

별도 Lean 관측에서는 약 4시간 24분에 전체 입력을 처리했고 마지막 보류 개수는 0이었다. C++와 Lean에서 매번 다음 번호·보류 개수·누적 비용을 대조해 772개 격자 모두 일치했다. `native_decide` 실행과 Lean 관측 실행의 공통 계산 모듈 8개는 Lean 소스, 증명 객체와 생성된 C의 해시도 일치한다. 진입점은 각각 [Runtime](HR/Runtime.lean)과 [Runner](Runner.lean)다.

`python -B lean/compare.py --recorded`는 저장된 별도 수치 기록의 각 격자 단계와 최종 정수 값을 대조한다. [입력 생성기](data/grid_hints.cpp)는 이 비교를 위해 C++로 별도 집계를 남긴다. [Runner](Runner.lean)는 컴파일한 Lean 함수를 호출해 관측 값을 남긴다. 증명 자체는 이 출력 파일을 읽지 않는다.

### 이 입력에서의 값

| 검사항목 | 계산 결과 | 필요한 조건 |
|---|---:|---:|
| 창별 최대 부하 | 0.867863483 미만 | 0.87 이하 |
| 긴 변 예산 | 0.009153449 미만 | 0.010 이하 |
| 짧은 변 예산 | 0.005023210 미만 | 0.006 이하 |
| 저장소 짧은 변 × √M | 0.664817 초과 | 0.4 이상 |
| 저장소 긴 변 × √M | 0.665014 미만 | 2 이하 |
| 저장소 넓이 × M | 0.442113 미만 | 0.55 이하 |

창별 최댓값은 155522번에서 시작하는 연속 16개 구간에서 얻었다. 이 값의 정확한 분자는 768444266560079114476이고 분모는 48 × 2⁶⁴이다. 긴 변과 짧은 변 합의 분자는 각각 168851324021678353과 92661860729527271이며 분모는 2⁶⁴이다.

첫 1,999장 이후 3,894,175,675장을 격자에, 4,695,756,917장을 나머지 행에 넣었다. 마지막에 보관한 일반 행이 4,793,806,540개이고 보조 조각으로 처리한 상자가 3,796,128,711개다. 창 기준 때문에 보조 조각으로 돌린 9,190개는 이 합계에 한 번만 포함된다. 위의 구체 수치들은 [별도 정수 기록](receipts/totals.txt)과 [Lean 관측 출력](receipts/full.log)으로 대조할 수 있다. 최종 정리는 검사식의 참과 거짓만 사용한다.

## 재현 방법

Python 3.11 이상과 [고정된 Lean 버전](../lean-toolchain)을 준비한다. 실행 기록은 64비트 Windows에서 Python 3.13.3과 Lean 4.35.0-rc3, Mathlib 커밋 `c55e6e786f49471c72fbddbec5415808896aec1e`로 얻었다. 전체 검증에는 Lean에 포함된 `leanc`가 필요하다. 아래 명령은 모두 저장소 루트에서 실행한다.

```sh
python -B verify.py
lake exe cache get
python -B lean/verify.py data
python -B lean/verify.py math
```

- 루트의 `verify.py`는 Python 표준 라이브러리만 써서 원고 수치와 입력, 소스 해시와 별도 실행 기록을 대조한다.
- `lake exe cache get`은 [고정된 의존성](../lake-manifest.json)을 준비한다. Mathlib과 그 의존 패키지의 빌드 경로는 `.lake/packages/` 아래에서 찾는다.
- `data`는 최초 절단, 공통분모, 초기 상자, 격자와 계수의 Lean 입력을 대조한다.
- `math`는 검사 성공을 명시적으로 가정한 표준 공리 부분과 기하학적 동치를 빌드하고 공리와 커널을 재검사한다. 기본 `lake build` 대상도 긴 유한 판정을 실행하지 않는다. Lake와 Python 드라이버는 각각 별도의 빌드 경로를 사용한다.

### 두 최종 정리까지 새로 검증하기

```sh
python -B lean/verify.py build
```

유한 계산을 맡는 아홉 개 모듈을 `lean -c`로 컴파일하고, 생성된 C를 수정 없이 `leanc`로 연결해 Lean에 로드한다. [계산 정리](HR/Evaluated.lean)에 약 4시간 27분이 소요됐다. 다른 증명 모듈을 빌드하고 최종 정리까지 재검사하는 시간은 별도다. 실행 중에 소스와 데이터를 수정하지 않는다.

객체는 `lean/build/`에, 실행 기록은 `temp/lean20/` 아래에 생성된다. 이 저장소에는 소스와 원래 검증 기록이 들어 있다. 첫 실행에는 전체 빌드가 필요하다. 이후 `python -B lean/verify.py check`로 계산의 입력과 객체를 대조하고 커널 검사를 다시 실행할 수 있다. 공리로 들어간 유한 계산을 이 커널 검사가 다시 수행하지는 않는다. 다른 버전에서 만든 객체와 충돌하면 새 복제본으로 시작한다.

`python -B lean/verify.py observe`는 같은 Lean 계산을 따로 실행해 격자별 상태와 최종 정수를 출력한다. `python -B lean/make_trace.py --rerun-search`는 C++20 컴파일러를 사용해 후보를 다시 찾아 저장된 일정과 대조한다. 두 명령은 선택 사항이다. 증명은 관측 로그를 읽지 않는다.

### 다른 Lean 파일에서 사용하기

같은 버전과 의존성이 갖춰진 환경에서 이 폴더의 `build`를 `LEAN_PATH`에 포함하고 가져올 수 있다. `python -B lean/task.py --path`가 이 프로젝트의 검색 경로를 출력한다.

```lean
import HR.Solved

#check HarmonicPacking.unit_square_packing
#print axioms HarmonicPacking.unit_square_packing
#check HarmonicPacking.one_based_packing
#print axioms HarmonicPacking.one_based_packing
```

### 검사 자료 해석

[CheckKernel.lean](CheckKernel.lean)은 외부 라이브러리를 로드하고 문제에 속한 모듈의 논리 선언들을 의존 순서로 `Lean.Kernel.Environment.replay`에 다시 제출한다. 이때 평가용 라이브러리를 로드하지 않는다. 외부 라이브러리는 이미 빌드된 것을 사용한다. Lean이 컴파일용으로 만든 `_unsafe_rec` 도우미는 커널의 논리 선언 재생 대상에서 제외되며, 예상하지 않은 제외가 나타나면 검사를 중지한다. [Review.lean.in](Review.lean.in)은 이 도우미도 포함해 선언 전체의 공리 의존성을 조사한다. [audit.py](audit.py)는 검사 전후 소스와 객체의 SHA-256 해시를 대조한다.

