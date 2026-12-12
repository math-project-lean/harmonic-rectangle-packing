# 조화 직사각형 포장 요약

모든 양의 정수 $n$에 대해 $1/n$과 $1/(n+1)$을 변으로 하는 직사각형을 한 장씩 단위 정사각형 안에 넣을 수 있다. 직각 회전과 경계 접촉은 허용한다. 내부는 쌍마다 겹치지 않고 남는 부분의 넓이는 0이다.

- 그림과 설명은 [한국어 논문](output/pdf/packing_ko.pdf) 또는 [영어 논문](output/pdf/packing_en.pdf)에서 읽을 수 있다. 원고는 [TeX 폴더](manuscript/round20/)에 있다.
- [최종 Lean 정리](lean/HR/Solved.lean)는 두 가지 표현을 제공한다. 유한 판정 한 건에만 `native_decide`를 사용했다.
- Python 3.11 이상에서 `python -B verify.py`로 기록과 수치를 확인할 수 있다. 전체 재계산은 [README](README.md)와 [검증 안내](lean/README_KO.md)를 따른다.
