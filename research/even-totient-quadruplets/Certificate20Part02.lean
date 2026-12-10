import Certificate20Base

namespace Certificate20

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem block4096 : Band 4096 4224 :=
  checkedBand 4096 128 (by decide +kernel)

private theorem block4224 : Band 4224 4352 :=
  checkedBand 4224 128 (by decide +kernel)

private theorem block4352 : Band 4352 4480 :=
  checkedBand 4352 128 (by decide +kernel)

private theorem block4480 : Band 4480 4608 :=
  checkedBand 4480 128 (by decide +kernel)

private theorem block4608 : Band 4608 4736 :=
  checkedBand 4608 128 (by decide +kernel)

private theorem block4736 : Band 4736 4864 :=
  checkedBand 4736 128 (by decide +kernel)

private theorem block4864 : Band 4864 4992 :=
  checkedBand 4864 128 (by decide +kernel)

private theorem block4992 : Band 4992 5120 :=
  checkedBand 4992 128 (by decide +kernel)

private theorem block5120 : Band 5120 5248 :=
  checkedBand 5120 128 (by decide +kernel)

private theorem block5248 : Band 5248 5376 :=
  checkedBand 5248 128 (by decide +kernel)

private theorem block5376 : Band 5376 5504 :=
  checkedBand 5376 128 (by decide +kernel)

private theorem block5504 : Band 5504 5632 :=
  checkedBand 5504 128 (by decide +kernel)

private theorem block5632 : Band 5632 5760 :=
  checkedBand 5632 128 (by decide +kernel)

private theorem block5760 : Band 5760 5888 :=
  checkedBand 5760 128 (by decide +kernel)

private theorem block5888 : Band 5888 6016 :=
  checkedBand 5888 128 (by decide +kernel)

private theorem block6016 : Band 6016 6144 :=
  checkedBand 6016 128 (by decide +kernel)

theorem part02 : Band 4096 6144 :=
  joinBands block4096 (joinBands block4224 (joinBands block4352 (joinBands block4480 (joinBands block4608 (joinBands block4736 (joinBands block4864 (joinBands block4992 (joinBands block5120 (joinBands block5248 (joinBands block5376 (joinBands block5504 (joinBands block5632 (joinBands block5760 (joinBands block5888 (block6016)))))))))))))))

end Certificate20
