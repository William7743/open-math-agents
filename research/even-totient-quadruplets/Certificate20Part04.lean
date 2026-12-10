import Certificate20Base

namespace Certificate20

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem block8192 : Band 8192 8320 :=
  checkedBand 8192 128 (by decide +kernel)

private theorem block8320 : Band 8320 8448 :=
  checkedBand 8320 128 (by decide +kernel)

private theorem block8448 : Band 8448 8576 :=
  checkedBand 8448 128 (by decide +kernel)

private theorem block8576 : Band 8576 8704 :=
  checkedBand 8576 128 (by decide +kernel)

private theorem block8704 : Band 8704 8832 :=
  checkedBand 8704 128 (by decide +kernel)

private theorem block8832 : Band 8832 8960 :=
  checkedBand 8832 128 (by decide +kernel)

private theorem block8960 : Band 8960 9088 :=
  checkedBand 8960 128 (by decide +kernel)

private theorem block9088 : Band 9088 9216 :=
  checkedBand 9088 128 (by decide +kernel)

private theorem block9216 : Band 9216 9344 :=
  checkedBand 9216 128 (by decide +kernel)

private theorem block9344 : Band 9344 9472 :=
  checkedBand 9344 128 (by decide +kernel)

private theorem block9472 : Band 9472 9600 :=
  checkedBand 9472 128 (by decide +kernel)

private theorem block9600 : Band 9600 9728 :=
  checkedBand 9600 128 (by decide +kernel)

private theorem block9728 : Band 9728 9856 :=
  checkedBand 9728 128 (by decide +kernel)

private theorem block9856 : Band 9856 9984 :=
  checkedBand 9856 128 (by decide +kernel)

private theorem block9984 : Band 9984 10112 :=
  checkedBand 9984 128 (by decide +kernel)

private theorem block10112 : Band 10112 10240 :=
  checkedBand 10112 128 (by decide +kernel)

theorem part04 : Band 8192 10240 :=
  joinBands block8192 (joinBands block8320 (joinBands block8448 (joinBands block8576 (joinBands block8704 (joinBands block8832 (joinBands block8960 (joinBands block9088 (joinBands block9216 (joinBands block9344 (joinBands block9472 (joinBands block9600 (joinBands block9728 (joinBands block9856 (joinBands block9984 (block10112)))))))))))))))

end Certificate20
