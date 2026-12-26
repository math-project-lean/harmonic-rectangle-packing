# 조화 직사각형의 단위 정사각형 포장

[English](README.en.md) · [한국어 논문](output/pdf/packing_ko.pdf) · [English paper](output/pdf/packing_en.pdf) · [Markdown 풀이](SOLUTION_KO.md) · [Lean 최종 정리](pure30/receipts/Answer.lean)

**모든 양의 정수 $n$에 대해 변의 길이가 $1/n$과 $1/(n+1)$인 직사각형을 한 장씩 같은 단위 정사각형 안에 놓을 수 있다.** 직각 회전과 경계 접촉을 허용하며, 서로 다른 두 직사각형의 내부는 겹치지 않는다.

$$
\sum_{n=1}^{\infty}\frac{1}{n(n+1)}
=\sum_{n=1}^{\infty}\left(\frac{1}{n}-\frac{1}{n+1}\right)=1.
$$

따라서 직사각형들의 내부를 모두 합친 뒤 남는 부분의 넓이는 0이다. 이 결론은 정사각형의 모든 점이 덮인다는 뜻까지 포함하지 않는다.

## 순수 Lean 증명

유한 배치부터 무한 확장까지 **`native_decide` 없이** 증명했다. [두 최종 정리의 공리 출력](pure30/receipts/P30Answer.log)에는 `propext`, `Classical.choice`, `Quot.sound`만 나온다. 외부 프로그램이 만든 수치표는 Lean이 검증하는 입력이다. 생성기가 올바르게 작동한다는 가정을 정리에 넣지 않았다.

| 무엇을 증명했나 | 정리와 근거 |
|---|---|
| 원래 좌표 조건을 만족하는 하나의 무한 배치가 존재한다. | [문제 정의](lean/HarmonicPacking.lean) · [`HarmonicPacking.unit_square_packing`](pure30/receipts/Answer.lean) |
| 번호를 1부터 세어 닫힌 직사각형의 포함, 내부의 분리, 남는 부분의 측도 0을 얻는다. | [기하학적 표현](lean/HR/Geometry.lean) · [`HarmonicPacking.one_based_packing`](pure30/receipts/Answer.lean) |
| 위치와 회전각으로도 같은 배치를 표현할 수 있다. | [`Mathoverflow34145.rectangles_pack_unit_square`](lean/P30/Angle.lean) · [타입과 공리](pure30/receipts/P30Angle.log) |

[최종 정리 열람본](pure30/receipts/Answer.lean)은 생성되는 `lean/P30/Evidence/Answer.lean`과 바이트가 같다. 나머지 대형 수치 파일을 내려받지 않고도 마지막 증명 단계를 읽을 수 있다.

## 남은 빈칸을 어떻게 쓰는가

처음 $N$장을 놓으면 남는 넓이는 정확히 $1/(N+1)$이다. 이 넓이가 가느다란 틈으로 흩어지면 다음 직사각형을 넣지 못할 수 있다. 그래서 빈칸의 높이에 따라 폭이 어떻게 분포하는지를 추적한다.

![10번부터 21번까지의 직사각형으로 만든 격자와 네 직사각형 사이의 주황색 틈 확대도](figures/grid.png)

*논문 제9절의 예. 네 직사각형 사이에 생긴 주황색 틈도 하나의 직사각형으로 기록한다.*

1. **유한 배치.** [처음 1,999장](lean/HR/Start.lean)을 놓은 뒤 남은 공간에 $2^{33}-1$번까지 배치한다. 순수 Lean 증명은 각 절단이 유효함을 보이고, [공간과 번호의 출입을 합산](lean/P30/Close.lean)해 빠지거나 중복된 조각이 없음을 증명한다.
2. **다음 단계.** 연속한 16개 높이 구간에 속하는 행들의 폭과 행 끝 조각을 제어한다. [360,448개 위치의 검사](lean/P30/Roll.lean)와 그 이후의 상계를 연결해 [무한 확장에 필요한 조건](lean/P30/Finish.lean)을 얻는다.
3. **무한 배치.** [확장 정리](lean/HR/Extension.lean)로 원하는 만큼 긴 유한 배치를 얻고, [콤팩트성](lean/HR/Limit.lean)으로 모든 번호에 동시에 맞는 배치를 얻는다.

[순수 Lean 증명 해설](pure30/METHOD_KO.md)은 절단표에서 시작 조건을 얻는 과정을 설명한다. [한국어 TeX](manuscript/round20/packing_ko.tex)와 [영어 TeX](manuscript/round20/packing_en.tex)의 제1–8절은 무한 확장을, 제9절은 논문에서 사용한 시작 배치를 다룬다. 논문과 두 Lean 증명에서 쓰는 유한 배치는 서로 다르다.

## 재현하기

저장소 루트에서 Python 3.11 이상으로 실행한다. **기록과 소스만 확인**하려면 표준 라이브러리로 충분하다.

```sh
python -B verify.py
```

이 명령은 배포 파일의 해시, 생성기 입력, 두 Lean 증명의 검증 기록과 논문의 계산 기록을 대조한다. 수치표 생성과 Lean 실행은 생략한다.

**순수 Lean 증명을 처음부터 빌드**하려면 [고정 Lean](lean-toolchain), [Mathlib](lakefile.toml), NumPy, `__int128`을 지원하는 C++20 g++가 필요하다. 저장소에는 생성 코드와 입력표를 넣었다. 수치 소스 48개 약 6.14 GB는 로컬에서 복원한다. 기준 환경에서는 복원과 빌드에 약 27 GB를 사용했으며 라이브러리 공간은 별도다.

```sh
lake exe cache get
python -B -X utf8 pure30/reconstruct.py
python -B -X utf8 pure30/build.py --packages .lake/packages --jobs 5
```

| 기준 환경에서 측정한 단계 | 시간 | 기록 |
|---|---:|---|
| 수치 소스 48개 복원 및 원본 해시 대조 | 3분 29초 | [복원 기록](pure30/receipts/reconstruction.json) |
| 원래 두 정리까지 전체 빌드 | 19분 13초 | [빌드 기록](pure30/receipts/run.json) |
| 회전각 정리 별도 빌드 | 59초 | [실행 기록](pure30/receipts/inspect.json) |
| 55개 단위의 독립 커널 재검사 | 1시간 17분 42초 | [전체 로그](pure30/receipts/replay.log) |

Windows 8코어, RAM 약 32 GiB, Lean 4.35.0-rc3에서 측정했다. 19분 13초는 Mathlib 의존성이 준비된 상태에서 이 문제의 빌드 객체 없이 시작한 시간이다. 표의 각 단계는 별도로 측정했다. [상세 실행법과 재검사 범위](pure30/README_KO.md)에서 필요한 단계만 선택할 수 있다.

## 기존 증명과 논문 재현

[2026년 12월 12일 공개본](https://github.com/math-project-lean/harmonic-rectangle-packing/tree/990c1bce2aa3dcfcaae14fbdc4f5a60a48256f32)의 소스와 실행 기록도 보존했다. 두 Lean 증명은 같은 이름의 정리를 각각 정의하므로 따로 빌드한다.

| 항목 | [순수 Lean 증명](pure30/README_KO.md) | [기존 Lean 증명](lean/README_KO.md) |
|---|---|---|
| 유한 부분 | 절단과 합산을 커널에서 검증 | `native_decide`로 유한 판정 1건 실행 |
| 표준 세 공리 외 의존성 | [없음](pure30/receipts/P30Answer.log) | [네이티브 계산 공리 1개](lean/receipts/final_theorems.log) |
| 시간의 측정 범위 | 두 정리까지 전체 빌드 19분 13초 | [유한 판정만 약 4시간 27분](lean/receipts/evaluation.json) |
| 마지막 단계 | [P30.Evidence.answer](pure30/receipts/Answer.lean) | [HR.Solved](lean/HR/Solved.lean) |

기존 증명은 유한 판정 한 건에 한해 Lean 컴파일러와 런타임을 추가로 신뢰한다. 고정 의존성을 준비한 뒤 `python -B lean/verify.py build`로 재현한다. 논문의 유한 배치는 `python -B verification/round20/run.py --full`로 재계산한다.

[논문 검산과 조판](verification/round20/README.md) · [파일 안내](PROJECT_INDEX_FOR_AI.md) · [배포 파일 해시](SHA256SUMS.txt)

이 저장소는 컴퓨터 보조 증명과 실행 기록을 공개한다. 외부 동료심사나 최초성에 관한 주장은 하지 않는다.
