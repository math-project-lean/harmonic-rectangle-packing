# 조화 직사각형 포장 저장소 안내

## 정리와 읽는 순서

1. [README](README.md)와 [English overview](README.en.md)에서 명제와 검증 범위를 확인한다.
2. [한국어 풀이](SOLUTION_KO.md) 또는 [영어 논문](output/pdf/packing_en.pdf) §§1–8에서 시작 조건과 무한 확장을, §9에서 시작 상태의 구성을 읽는다.
3. [문제 정의](lean/HarmonicPacking.lean)에서 번호는 `k+1`이다. [기하 표현](lean/HR/Geometry.lean)은 `n≥1`을 직접 쓰며 내부의 서로소성과 남은 집합의 측도까지 포함한다. [두 최종 정리](lean/HR/Solved.lean)가 진입점이다.
4. [모듈 안내](lean/README_KO.md)에서 [유한 검증기의 정확성](lean/HR/FrameProof.lean), [시작 조건](lean/HR/Seed.lean), [확장](lean/HR/Extension.lean), [극한](lean/HR/Limit.lean)의 관계를 확인한다.
5. [논문 재현 안내](verification/round20/README.md)와 [Lean 검사 기록](lean/receipts/)에 각 계산의 실행 방법과 결과가 있다. `.lake/`, `lean/build/`, `temp/`는 생성 디렉터리다.

## 핵심 구분

- 처음 1,999장은 유리수 절단으로 검증하고, 다음 단계에서 첫 8,589,934,591장을 모두 배치한다. 잔여 넓이만으로는 이후 배정 가능성이 따라오지 않는다. 연속 16개 높이 구간의 폭 상계와 끝조각의 두 변 합을 함께 제어한다.
- 논문은 112비트 구간의 771개 격자를, Lean은 80비트 구간의 772개 격자를 사용한다. 각 증인은 같은 충분조건을 만족하지만 집계값은 서로 다르다.
- [HR.of_checkInstance](lean/HR/Conclusion.lean)는 명시적 유한 판정을 가정한다. 이 판정을 [별도 정리](lean/HR/Evaluated.lean)에서 `native_decide`로 증명한다. 두 최종 정리는 해당 계산에 한해 Lean 컴파일러와 런타임을 신뢰한다. [공리 목록](lean/receipts/Solved-axioms.txt)을 참조한다.
- 86개 모듈의 선언 3,208개를 조사했다. 3,189개를 커널에서 재검사했고, 컴파일러의 재귀 보조 정의 19개는 원본과 대응을 확인했다.

## 검증과 유지보수

루트에서 `python -B verify.py`로 배포본을 검사한다. 이 검사는 저장한 결과와 소스의 일관성을 조사한다. 새로운 전체 Lean 검증은 `lake exe cache get` 후 `python -B lean/verify.py build`로 실행한다. 유한 판정만 약 4시간 27분이 걸린 기록이 있다. 표준 공리 부분은 `python -B lean/verify.py math`로 검사한다.

기존 증명 소스는 바이트 단위로 고정되어 있다. 줄바꿈을 자동 변환하면 소스 해시가 바뀐다. 증명 변경 시 검증 기록을 이전 결과와 구별하고 관련 검사를 다시 수행한다. `SHA256SUMS.txt`는 자기 자신을 제외한 공개 파일의 해시 목록이다. 버전 일치 확인용이며 별도 서명이 아니다.
