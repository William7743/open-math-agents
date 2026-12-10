import Certificate20Base

namespace Certificate20

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem block20480 : Band 20480 20608 :=
  checkedBand 20480 128 (by decide +kernel)

private theorem block20608 : Band 20608 20736 :=
  checkedBand 20608 128 (by decide +kernel)

private theorem block20736 : Band 20736 20864 :=
  checkedBand 20736 128 (by decide +kernel)

private theorem block20864 : Band 20864 20992 :=
  checkedBand 20864 128 (by decide +kernel)

private theorem block20992 : Band 20992 21120 :=
  checkedBand 20992 128 (by decide +kernel)

private theorem block21120 : Band 21120 21248 :=
  checkedBand 21120 128 (by decide +kernel)

private theorem block21248 : Band 21248 21376 :=
  checkedBand 21248 128 (by decide +kernel)

private theorem block21376 : Band 21376 21504 :=
  checkedBand 21376 128 (by decide +kernel)

private theorem block21504 : Band 21504 21632 :=
  checkedBand 21504 128 (by decide +kernel)

private theorem block21632 : Band 21632 21760 :=
  checkedBand 21632 128 (by decide +kernel)

private theorem block21760 : Band 21760 21888 :=
  checkedBand 21760 128 (by decide +kernel)

private theorem block21888 : Band 21888 22016 :=
  checkedBand 21888 128 (by decide +kernel)

private theorem block22016 : Band 22016 22144 :=
  checkedBand 22016 128 (by decide +kernel)

private theorem block22144 : Band 22144 22272 :=
  checkedBand 22144 128 (by decide +kernel)

private theorem block22272 : Band 22272 22400 :=
  checkedBand 22272 128 (by decide +kernel)

private theorem block22400 : Band 22400 22528 :=
  checkedBand 22400 128 (by decide +kernel)

theorem part10 : Band 20480 22528 :=
  joinBands block20480 (joinBands block20608 (joinBands block20736 (joinBands block20864 (joinBands block20992 (joinBands block21120 (joinBands block21248 (joinBands block21376 (joinBands block21504 (joinBands block21632 (joinBands block21760 (joinBands block21888 (joinBands block22016 (joinBands block22144 (joinBands block22272 (block22400)))))))))))))))

end Certificate20
