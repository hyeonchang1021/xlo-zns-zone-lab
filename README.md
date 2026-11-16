# XLO-ZNS 존 배치 실험실

암호화 ZNS SSD에서 키 도메인(테넌트 클래스와 키 epoch)을 고려한 존 배치 정책 7종을 이벤트 단위로 시뮬레이션하고 시각화하는 웹 페이지입니다.

## 파일

| 파일 | 내용 |
|---|---|
| `index.html` | 시각화 페이지: 존 지도, 열린 존 슬롯, 실시간 지표와 그래프, 측정 보고서, 정책 비교 |
| `sim.js` | 시뮬레이터 엔진. `xlo_zns_sim.py`를 JavaScript로 옮긴 것 |
| `xlo_zns_sim.py` | 원본 Python 시뮬레이터 (XLO-ZNS 논문 3–4절 모델) |

## 정책

| 정책 | 설명 |
|---|---|
| `base` | 암호화 없음, 가장 덜 찬 열린 존 |
| `naive` | 암호화, 배치는 base와 같음 |
| `strict` | 4단계 규칙, 크기가 맞을 때만 |
| `finish` | 4단계 규칙, 자리가 모자라면 존을 finish |
| `cap` | finish + 클래스당 열린 존 최대 1개 |
| `epfin` | finish + 키 epoch가 바뀌면 그 클래스 존을 finish |
| `static` | 클래스마다 열린 존 하나, 공유 없음 (MOR ≥ 클래스 수) |

## Python과의 일치

`sim.js`는 Python의 `random.Random`(Mersenne Twister, 정수 시드 방식, `random`/`gauss`/`expovariate`/`uniform`)과 `round()`의 짝수 반올림을 그대로 구현합니다. 같은 정책·seed·파라미터에서 `report()`와 같은 값이 나옵니다.

```
python xlo_zns_sim.py finish 1 warm=6.0 meas=4.0
```

`epfin`은 기본 파라미터에서 prefill 도중 `placement stalled`로 멈춥니다. 원본 Python도 같습니다. prefill에는 회수가 없는데 epfin은 키 회전마다 덜 찬 존을 finish하므로 빈 존이 먼저 바닥납니다. `occ=0.3`이나 `rot=65536` 이상이면 실행됩니다.

## 로컬 실행

빌드 과정은 없습니다. 정적 서버로 열면 됩니다.

```
python -m http.server 8000
```

그다음 http://localhost:8000 을 엽니다.
