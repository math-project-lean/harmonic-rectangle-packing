# 조화 직사각형의 단위 정사각형 포장

[English](README.en.md) · [한국어 논문 PDF](output/pdf/packing_ko.pdf) · [English paper](output/pdf/packing_en.pdf) · [Markdown 풀이](SOLUTION_KO.md) · [Lean 최종 정리](lean/HR/Solved.lean)

**모든 양의 정수 $n$에 대해 $\frac{1}{n}\times\frac{1}{n+1}$ 직사각형을 한 장씩 단위 정사각형 안에 놓을 수 있다.** 직각 회전과 경계 접촉을 허용하고, 서로 다른 두 직사각형의 내부는 겹치지 않는다.

넓이의 합은 정확히 1이다.

$$
\sum_{n=1}^{\infty} \frac{1}{n(n+1)}
= \sum_{n=1}^{\infty} \left(\frac{1}{n}-\frac{1}{n+1}\right) = 1.
$$

따라서 배치가 끝나면 덮이지 않은 부분의 넓이는 0이다. 모든 점을 덮는다는 주장은 하지 않는다.

## 남은 빈칸을 어떻게 쓰는가

$N$장까지 놓으면 남은 넓이는 항상 $1/(N+1)$이다. 어려운 점은 그 넓이가 가느다란 틈으로 흩어져 다음 직사각형을 놓지 못할 수 있다는 것이다.

![10번부터 21번까지의 직사각형으로 만든 격자와 네 직사각형 사이의 주황색 틈 확대도](figures/grid.png)

*논문 §9의 작은 예. 네 직사각형 사이에 생긴 주황색 틈도 하나의 직사각형으로 기록한다.*

1. **시작 배치** — 첫 1,999장은 유리수로 절단한다. 뒤이어 일부 번호를 모아 그림처럼 엇갈린 격자를 만든다. 총 $2^{33}-1$장을 놓은 시점에서 남은 빈칸을 높이별로 분류한다.
2. **다음 단계의 보장** — 연속된 16개 높이 구간의 폭을 함께 제어한다. 행마다 배정할 번호를 정수로 반올림할 때 새로 생길 틈에도 같은 조건이 유지되도록 한다. 행 끝의 조각은 따로 계산한다.
3. **무한 배치** — 이 조건이 보존되므로 원하는 만큼 긴 유한 배치를 얻는다. Lean에서는 [확장 정리](lean/HR/Extension.lean)와 [콤팩트성](lean/HR/Limit.lean)을 이용해 모든 번호에 동시에 맞는 배치를 얻는다.

[한국어 TeX](manuscript/round20/packing_ko.tex)와 [영어 TeX](manuscript/round20/packing_en.tex)에서 §§1–8은 무한 확장을, §9는 시작 조건의 검증을 다룬다.

## Lean에서 확인한 범위

| 확인할 내용 | 소스와 기록 |
|---|---|
| 원래 좌표 조건과 기하학적 표현 | [정의](lean/HarmonicPacking.lean) · [두 표현의 동치](lean/HR/Geometry.lean) |
| 검사기가 성공하면 시작 조건이 성립하는 이유 | [유한 검증기의 정확성](lean/HR/FrameProof.lean) · [표준 공리만 쓰는 조건부 정리](lean/HR/Conclusion.lean) |
| 유한 판정 한 건 | [계산 정리](lean/HR/Evaluated.lean) · [실행 기록](lean/receipts/evaluation.json) |
| 두 최종 정리 | [증명](lean/HR/Solved.lean) · [타입과 공리](lean/receipts/final_theorems.log) · [커널 검사](lean/receipts/Solved-kernel.txt) |

두 최종 정리에는 별도 가정이 없다. **유한 배치의 판정 한 건에만 `native_decide`를 사용하므로 Lean 컴파일러와 런타임도 신뢰한다.** 검증기의 정확성, 무한 확장, 기하학적 동치는 표준 세 공리만 쓴다. [전체 공리 검사](lean/receipts/Solved-axioms.txt)와 [모듈별 안내](lean/README_KO.md)에서 구분을 확인할 수 있다.

논문과 Lean은 같은 충분조건을 만족하는 서로 다른 시작 배치를 사용한다. 논문의 계산은 112비트 구간과 격자 771개, Lean 계산은 80비트 구간과 격자 772개를 쓴다. 각 구성의 수치는 해당 구성 안에서만 비교한다. Lean 증명이 C++ 실행 결과를 전제로 사용하지는 않는다.

## 재현하기

저장소 루트에서 Python 3.11 이상으로 실행한다. 기본 검사는 표준 라이브러리만 쓴다.

```sh
python -B verify.py
```

이 명령은 논문의 유한 계산 기록과 47개 부등식, Lean 입력과 소스 해시, 772개 격자의 별도 관측값을 확인한다. 전체 기하 계산과 Lean 증명을 처음부터 다시 실행하려면 아래에서 원하는 명령을 고른다.

| 목적 | 루트에서 실행할 명령 |
|---|---|
| 논문의 시작 배치 재계산 | `python -B verification/round20/run.py --full` |
| 고정 버전의 Lean 의존성 준비 | `lake exe cache get` |
| 표준 공리 부분 빌드와 검사 | `python -B lean/verify.py math` |
| 유한 판정과 두 최종 정리까지 빌드 및 검사 | `python -B lean/verify.py build` |
| 위에서 만든 증명 객체 재검사 | `python -B lean/verify.py check` |

논문 전체 계산에는 64비트 C++20 컴파일러가 필요하다. Lean은 [4.35.0-rc3](lean-toolchain)와 [고정된 Mathlib](lakefile.toml)을 사용한다. 전체 빌드에서 유한 판정에만 약 4시간 27분이 걸렸다. 실행 시간은 환경에 따라 달라진다. 컴파일된 객체는 저장소에 포함하지 않았다.

[논문 검산과 조판 안내](verification/round20/README.md) · [Lean 재현 안내](lean/README_KO.md) · [핵심 파일 안내](PROJECT_INDEX_FOR_AI.md)

이 저장소에는 컴퓨터 보조 증명과 실행 기록을 공개한다. 외부 동료심사나 최초성에 관한 주장은 하지 않는다.
