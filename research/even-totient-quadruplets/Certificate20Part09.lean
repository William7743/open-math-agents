import Certificate20Base

namespace Certificate20

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem block18432 : Band 18432 18560 :=
  checkedBand 18432 128 (by decide +kernel)

private theorem block18560 : Band 18560 18688 :=
  checkedBand 18560 128 (by decide +kernel)

private theorem block18688 : Band 18688 18816 :=
  checkedBand 18688 128 (by decide +kernel)

private theorem block18816 : Band 18816 18944 :=
  checkedBand 18816 128 (by decide +kernel)

private theorem block18944 : Band 18944 19072 :=
  checkedBand 18944 128 (by decide +kernel)

private theorem block19072 : Band 19072 19200 :=
  checkedBand 19072 128 (by decide +kernel)

private theorem block19200 : Band 19200 19328 :=
  checkedBand 19200 128 (by decide +kernel)

private theorem block19328 : Band 19328 19456 :=
  checkedBand 19328 128 (by decide +kernel)

private theorem block19456 : Band 19456 19584 :=
  checkedBand 19456 128 (by decide +kernel)

private theorem block19584 : Band 19584 19712 :=
  checkedBand 19584 128 (by decide +kernel)

private theorem block19712 : Band 19712 19840 :=
  checkedBand 19712 128 (by decide +kernel)

private theorem block19840 : Band 19840 19968 :=
  checkedBand 19840 128 (by decide +kernel)

private theorem block19968 : Band 19968 20096 :=
  checkedBand 19968 128 (by decide +kernel)

private theorem block20096 : Band 20096 20224 :=
  checkedBand 20096 128 (by decide +kernel)

private theorem block20224 : Band 20224 20352 :=
  checkedBand 20224 128 (by decide +kernel)

private theorem block20352 : Band 20352 20480 :=
  checkedBand 20352 128 (by decide +kernel)

theorem part09 : Band 18432 20480 :=
  joinBands block18432 (joinBands block18560 (joinBands block18688 (joinBands block18816 (joinBands block18944 (joinBands block19072 (joinBands block19200 (joinBands block19328 (joinBands block19456 (joinBands block19584 (joinBands block19712 (joinBands block19840 (joinBands block19968 (joinBands block20096 (joinBands block20224 (block20352)))))))))))))))

end Certificate20
