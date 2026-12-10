import Certificate20Base

namespace Certificate20

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem block0 : Band 0 128 :=
  checkedBand 0 128 (by decide +kernel)

private theorem block128 : Band 128 256 :=
  checkedBand 128 128 (by decide +kernel)

private theorem block256 : Band 256 384 :=
  checkedBand 256 128 (by decide +kernel)

private theorem block384 : Band 384 512 :=
  checkedBand 384 128 (by decide +kernel)

private theorem block512 : Band 512 640 :=
  checkedBand 512 128 (by decide +kernel)

private theorem block640 : Band 640 768 :=
  checkedBand 640 128 (by decide +kernel)

private theorem block768 : Band 768 896 :=
  checkedBand 768 128 (by decide +kernel)

private theorem block896 : Band 896 1024 :=
  checkedBand 896 128 (by decide +kernel)

private theorem block1024 : Band 1024 1152 :=
  checkedBand 1024 128 (by decide +kernel)

private theorem block1152 : Band 1152 1280 :=
  checkedBand 1152 128 (by decide +kernel)

private theorem block1280 : Band 1280 1408 :=
  checkedBand 1280 128 (by decide +kernel)

private theorem block1408 : Band 1408 1536 :=
  checkedBand 1408 128 (by decide +kernel)

private theorem block1536 : Band 1536 1664 :=
  checkedBand 1536 128 (by decide +kernel)

private theorem block1664 : Band 1664 1792 :=
  checkedBand 1664 128 (by decide +kernel)

private theorem block1792 : Band 1792 1920 :=
  checkedBand 1792 128 (by decide +kernel)

private theorem block1920 : Band 1920 2048 :=
  checkedBand 1920 128 (by decide +kernel)

theorem part00 : Band 0 2048 :=
  joinBands block0 (joinBands block128 (joinBands block256 (joinBands block384 (joinBands block512 (joinBands block640 (joinBands block768 (joinBands block896 (joinBands block1024 (joinBands block1152 (joinBands block1280 (joinBands block1408 (joinBands block1536 (joinBands block1664 (joinBands block1792 (block1920)))))))))))))))

end Certificate20
