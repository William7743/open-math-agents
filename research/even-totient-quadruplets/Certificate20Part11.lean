import Certificate20Base

namespace Certificate20

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem block22528 : Band 22528 22656 :=
  checkedBand 22528 128 (by decide +kernel)

private theorem block22656 : Band 22656 22784 :=
  checkedBand 22656 128 (by decide +kernel)

private theorem block22784 : Band 22784 22912 :=
  checkedBand 22784 128 (by decide +kernel)

private theorem block22912 : Band 22912 23040 :=
  checkedBand 22912 128 (by decide +kernel)

private theorem block23040 : Band 23040 23168 :=
  checkedBand 23040 128 (by decide +kernel)

private theorem block23168 : Band 23168 23296 :=
  checkedBand 23168 128 (by decide +kernel)

private theorem block23296 : Band 23296 23424 :=
  checkedBand 23296 128 (by decide +kernel)

private theorem block23424 : Band 23424 23552 :=
  checkedBand 23424 128 (by decide +kernel)

private theorem block23552 : Band 23552 23680 :=
  checkedBand 23552 128 (by decide +kernel)

private theorem block23680 : Band 23680 23808 :=
  checkedBand 23680 128 (by decide +kernel)

private theorem block23808 : Band 23808 23936 :=
  checkedBand 23808 128 (by decide +kernel)

private theorem block23936 : Band 23936 24064 :=
  checkedBand 23936 128 (by decide +kernel)

private theorem block24064 : Band 24064 24192 :=
  checkedBand 24064 128 (by decide +kernel)

private theorem block24192 : Band 24192 24320 :=
  checkedBand 24192 128 (by decide +kernel)

private theorem block24320 : Band 24320 24448 :=
  checkedBand 24320 128 (by decide +kernel)

private theorem block24448 : Band 24448 24576 :=
  checkedBand 24448 128 (by decide +kernel)

theorem part11 : Band 22528 24576 :=
  joinBands block22528 (joinBands block22656 (joinBands block22784 (joinBands block22912 (joinBands block23040 (joinBands block23168 (joinBands block23296 (joinBands block23424 (joinBands block23552 (joinBands block23680 (joinBands block23808 (joinBands block23936 (joinBands block24064 (joinBands block24192 (joinBands block24320 (block24448)))))))))))))))

end Certificate20
