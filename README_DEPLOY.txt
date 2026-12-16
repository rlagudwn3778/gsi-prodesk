[GSI × Culture Capital · Pro-Desk 실시간 배포 가이드]

1. 클라우드 간편 배포 (Render / Railway / 클라우드타입 등)
- 이 폴더 파일 전체를 GitHub 또는 프로젝트에 업로드
- Build Command: pip install -r requirements.txt
- Start Command: gunicorn app:app --bind 0.0.0.0:$PORT
- 배포 완료 후 발급된 https://... 주소로 접속하면 실시간 시세 연동 완료!

2. 팀장별 커스텀 지표 & 고객 전용 링크 발급
- 접속 후 오른쪽 위 [⚙️] 클릭
- 팀장명, 24시 상담 링크, 텔레그램 링크, 커스텀 지표(이름/단기EMA/장기EMA/밴드폭), 고객 코드, 목표 랏수 입력
- [적용 및 링크 생성] 누르면 생성된 ?cfg=... URL을 고객에게 바로 전달
