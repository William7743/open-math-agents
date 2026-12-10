import Certificate20Base

namespace Certificate20

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem block24576 : Band 24576 24704 :=
  checkedBand 24576 128 (by decide +kernel)

private theorem block24704 : Band 24704 24832 :=
  checkedBand 24704 128 (by decide +kernel)

private theorem block24832 : Band 24832 24960 :=
  checkedBand 24832 128 (by decide +kernel)

private theorem block24960 : Band 24960 25000 :=
  checkedBand 24960 40 (by decide +kernel)

theorem part12 : Band 24576 25000 :=
  joinBands block24576 (joinBands block24704 (joinBands block24832 (block24960)))

end Certificate20
