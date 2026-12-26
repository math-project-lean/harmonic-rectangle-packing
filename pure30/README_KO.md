# 조화 직사각형의 무한 포장 · 순수 Lean 검증

**기준 환경에서 원래 두 정리까지 19분 13.261초에 빌드했다.** 수치표 복원, 회전각 정리, 독립 커널 재검사는 별도로 측정했다. 빌드 전에 준비한 것은 Lean과 Mathlib 및 그 의존 라이브러리의 객체다. 이 문제의 객체는 빈 디렉터리에서 모두 새로 만들었다.

[증명 방법](METHOD_KO.md) · [원래 문제](../lean/HarmonicPacking.lean) · [최종 적용](receipts/Answer.lean) · [빌드 기록](receipts/run.json) · [두 정리의 공리](receipts/P30Answer.log) · [커널 재검사](receipts/replay.log)

## 결론과 검사 범위

모든 양의 정수 $n$에 대해 $1/n\times 1/(n+1)$ 직사각형을 같은 단위 정사각형에 한 장씩 놓을 수 있다. 직각 회전과 경계 접촉은 허용한다. 서로 다른 두 직사각형의 내부는 겹치지 않으며, 내부들을 합친 뒤 남는 부분의 넓이는 0이다.

| 확인한 선언 | 결론 |
|---|---|
| `HarmonicPacking.unit_square_packing` | 모든 번호에 동시에 유효한 배치가 존재한다. [UnitSquareQuestion](../lean/HarmonicPacking.lean)에는 유한 배치표에 관한 전제가 없다. |
| `HarmonicPacking.one_based_packing` | [GeometricConclusion](../lean/HR/Geometry.lean)은 번호를 1부터 세고 실제 닫힌 직사각형의 포함, 내부 분리, 남은 부분의 측도 0을 명시한다. |
| `Mathoverflow34145.rectangles_pack_unit_square` | [별도 적용](../lean/P30/Angle.lean)에서 위치와 회전각을 쓰는 `Configuration`의 존재를 얻는다. [출력](receipts/P30Angle.log)에 전체 타입과 공리가 있다. |

세 정리는 모두 추가 가정 없이 `propext`, `Classical.choice`, `Quot.sound`만 사용한다. `sorry`, 별도 공리, `native_decide`, `native_decode`를 쓰지 않는다. 1번부터 $2^{33}-1=8{,}589{,}934{,}591$번까지의 배치와 잔여 공간의 조건을 [Seed](../lean/HR/Seed.lean)로 묶고 [Seed.extend](../lean/HR/Extension.lean)에 넘겼다. 이로써 무한 배치까지 증명한다.

## 공개 저장소에서 시작하기

[저장소 첫 화면](../README.md) · [English instructions](../README.en.md)

모든 명령은 저장소 루트에서 실행한다. Python 3.11 이상을 사용한다. 빠른 확인에는 표준 라이브러리만 필요하다. 직접 빌드할 때는 고정된 Lean·Mathlib과 수치표 복원용 NumPy 및 C++20 g++가 필요하다.

GitHub에는 생성기, 입력표, 증명 소스와 기록을 담았다. [최종 적용 열람본](receipts/Answer.lean)은 복원할 48개 소스 중 하나를 미리 읽을 수 있도록 보관한 것이다. `python -B verify.py`가 [원본 해시](evidence.sha256)와 대조한다. 빌드는 복원한 `lean/P30/Evidence/Answer.lean`을 사용한다. 기존 `HR.Solved`와는 정리 이름이 같으므로 별도 환경에서 빌드한다.

### 빠른 확인

```powershell
python -B -X utf8 pure30/verify_inputs.py
```

표준 Python만으로 작은 소스, 표와 목록의 해시, 412개 묶음의 비용 합계, 네 재배열 표의 양쪽 개수를 확인한다. 큰 파일을 읽지 않아 저장소를 내려받은 직후에도 실행할 수 있다.

### 수치 소스 복원

```powershell
python -B -X utf8 pure30/reconstruct.py
```

Windows에서 Python 3.13.3, NumPy 2.2.6, MinGW-w64 g++ 13.2.0을 사용했다. 컴파일러는 `__int128`을 지원해야 한다. [복원 기록](receipts/reconstruction.json)에서 3분 29.453초에 Lean 소스 48개를 만들었고 모두 [원본 해시](evidence.sha256)와 일치했다. [입력 대조 기록](receipts/provenance.json)에 당시의 생성기·표·목록 27개 파일을 고정했다. 복원기만 C++와 NumPy를 사용하며 Lean 빌드는 이 프로그램을 호출하지 않는다.

복원 데이터는 `temp/pure30/numbers-…` 아래에서 만든다. `lean/P30/Evidence`가 없으면 검사를 통과한 결과만 설치한다. 기존 폴더가 있으면 파일을 보존하고 일치 여부를 확인한다. 기준 환경에서 복원 중간 파일과 결과의 합계는 약 16.1 GB, 이어서 빌드할 때 추가로 약 10.7 GB를 썼다. 라이브러리와 압축 파일에 필요한 공간은 별도다.

### 보관 기록과 수치표 대조

수치 소스가 있는 상태에서 다음 두 명령을 사용할 수 있다.

```powershell
python -B -X utf8 pure30/audit.py recorded
python -B -X utf8 pure30/verify_inputs.py --decode
```

첫 명령은 원본 소스, 저장한 빌드·재검사 기록과 공리 출력을 대조한다. 두 번째 명령은 6,140,873,702바이트의 Lean 파일 48개에서 4,020개 문자열을 읽어 정수표로 되돌린다. 원본 4,603,513,520바이트의 [표별 해시](raw.sha256)를 모두 확인하고 360,448개 시작 위치의 정수 부하 상한과 마지막 상태를 다시 계산한다. [관측한 최대 상한](receipts/decode.log)은 195,708번 위치에서 약 0.83808이다. 두 명령 모두 Lean을 실행하지 않는다.

## 새 빌드

| 항목 | 확인한 버전 |
|---|---|
| Lean | `4.35.0-rc3` · `470d5ce1400764999581fd26d5d72b00d990b0f4` |
| Mathlib | `c55e6e786f49471c72fbddbec5415808896aec1e` |
| 실행 환경 | Windows x86-64 · 물리 8코어, 논리 프로세서 16개 · 약 31.3 GiB RAM · 동시 Lean 최대 5개 |

```powershell
lake exe cache get
python -B -X utf8 pure30/build.py --packages .lake/packages --jobs 5
```

[빌드 도구](build.py)는 [lean-toolchain](../lean/lean-toolchain)과 같은 Lean을 찾는다. 최초 검증에 사용한 도구를 그대로 배포하므로 독립 저장소에서는 위 명령처럼 `--packages .lake/packages`를 지정한다. 이 폴더에는 `mathlib/.lake/build/lib/lean` 등 이미 빌드된 각 패키지의 라이브러리가 있어야 한다. 사용한 패키지 목록은 [run.json](receipts/run.json)의 `tool.packages`에 있다. 경로가 다르면 빌드 및 아래 재검사 명령에 `--packages`와 해당 packages 폴더 경로를 붙인다. Lean 실행 파일은 `--lean`으로 지정할 수 있다.

[조립기](layout.py)가 일반 소스 119개와 수치 적용 48개를 54개 단위로 묶는다. 원본별 범위를 구분하고 import 경로 및 확인용 출력 명령을 정리한다. [숫자 표기](../lean/P30/Literal.lean)와 [트리 표기](../lean/P30/Binary.lean)는 소스 속 문자열을 자연수와 표를 나타내는 식으로 읽는다. 주장하는 등식과 부등식은 `by decide +kernel` 등의 증명으로 확인한다. 외부 숫자 파일, 이전 프로젝트 객체, 기존 `HR.Evaluated`와 `HR.Solved`는 증명 경로에 없다.

빌드할 때마다 `temp/pure30/` 아래에 새 UTC 실행 ID가 생긴다. `src`에 실제 Lean 입력, `obj`에 새 객체, `logs`에 진단, `events.log`에 시작과 종료, `run.json`에 의존 관계와 해시가 남는다. [첫 성공 실행](receipts/events.log)의 1,153.261초에는 조립, 모든 로컬 증명과 수치 판정, 최종 정리, 객체 작성 및 해시 확인이 포함된다. 별도로 측정한 수치 복원 시간을 더한 값은 22분 42.714초다. 두 단계의 연속 실측은 하지 않았다.

시간은 기기와 동시 작업에 따라 달라진다. 메모리가 부족하면 `--jobs`를 낮출 수 있다. 빌드를 마쳤더라도 1,800초를 넘으면 종료 코드 2를 반환한다. 현재 `audit.py`의 기록 검사는 한도 내에 성공한 빌드를 요구한다.

## 독립 커널 재검사

새로 빌드한 뒤 이 폴더에서 가장 최근 빌드를 검사하는 PowerShell 명령이다. 여러 빌드를 병행했다면 `$run`을 해당 실행 ID로 지정한다.

```powershell
$run = (Get-ChildItem -LiteralPath temp/pure30 -Directory |
    Where-Object { $_.Name -match '^\d{8}T\d{12}Z$' } |
    Sort-Object Name -Descending | Select-Object -First 1).Name
python -B -X utf8 pure30/audit.py replay $run --packages .lake/packages
```

**[전체 재검사](receipts/replay.json)가 55개 모듈에서 종료 코드 0으로 통과했다.** 이 명령은 소스와 객체의 해시 대조를 포함해 1시간 17분 41.725초가 걸렸다. 원래 두 정리의 19분 13.261초 빌드를 마친 후에 수행했다. 최초 시도는 26개에서 중단되어 완주 기록이 한 번 있다. 각도 정리는 처음에 별도로 59.205초에 빌드했으며 완주한 재검사에서는 그 객체를 재사용했다.

[검사기](../lean/P30/Audit.lean)는 Lean과 Mathlib을 시작 환경으로 사용한다. 공통 부모 21개를 먼저 검사하고, 서로 독립적인 자식 32개를 각각 같은 부모에서 `Lean.Kernel.Environment.replay`로 검사한다. 그 뒤 저장된 부모 53개의 타입·universe 매개변수·값을 대조하고 두 최종 소비자를 검사한다. 논리 선언에서는 타입과 존재하는 본문을 따라 공리까지 추적한다. Lean이 자동 생성한 재귀 실행 보조물은 대응하는 안전한 정의, 타입, universe, 본문의 닫힘과 구문상 의존성을 따로 확인한다.

전체 34,387개 선언 중 논리 선언 34,368개를 검사했고 본문 34,171개를 대조했다. 나머지 19개는 위의 컴파일러 보조물이다. [저장된 객체 검사](receipts/inspect.log)와 [커널 재검사](receipts/replay.log)의 모듈별 선언 수, 정리 타입 및 의존 공리 결과가 일치했다. 프로젝트가 도입한 공리는 0개다.

`recorded`는 이 저장소의 최초 순수 Lean 성공 기록을 확인한다. 다른 빌드의 결과는 그 실행 폴더에서 확인한다. 재검사기는 같은 이름의 로그를 덮어쓰지 않는다. `serial` 모드는 자식들을 한 환경에 차례대로 추가하는 별도 실행 방식이다. 빌드 시간은 위에 명시한 버전과 환경에서 측정한 값이다.
