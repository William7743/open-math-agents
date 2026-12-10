import Certificate20Base

namespace Certificate20

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem block6144 : Band 6144 6272 :=
  checkedBand 6144 128 (by decide +kernel)

private theorem block6272 : Band 6272 6400 :=
  checkedBand 6272 128 (by decide +kernel)

private theorem block6400 : Band 6400 6528 :=
  checkedBand 6400 128 (by decide +kernel)

private theorem block6528 : Band 6528 6656 :=
  checkedBand 6528 128 (by decide +kernel)

private theorem block6656 : Band 6656 6784 :=
  checkedBand 6656 128 (by decide +kernel)

private theorem block6784 : Band 6784 6912 :=
  checkedBand 6784 128 (by decide +kernel)

private theorem block6912 : Band 6912 7040 :=
  checkedBand 6912 128 (by decide +kernel)

private theorem block7040 : Band 7040 7168 :=
  checkedBand 7040 128 (by decide +kernel)

private theorem block7168 : Band 7168 7296 :=
  checkedBand 7168 128 (by decide +kernel)

private theorem block7296 : Band 7296 7424 :=
  checkedBand 7296 128 (by decide +kernel)

private theorem block7424 : Band 7424 7552 :=
  checkedBand 7424 128 (by decide +kernel)

private theorem block7552 : Band 7552 7680 :=
  checkedBand 7552 128 (by decide +kernel)

private theorem block7680 : Band 7680 7808 :=
  checkedBand 7680 128 (by decide +kernel)

private theorem block7808 : Band 7808 7936 :=
  checkedBand 7808 128 (by decide +kernel)

private theorem block7936 : Band 7936 8064 :=
  checkedBand 7936 128 (by decide +kernel)

private theorem block8064 : Band 8064 8192 :=
  checkedBand 8064 128 (by decide +kernel)

theorem part03 : Band 6144 8192 :=
  joinBands block6144 (joinBands block6272 (joinBands block6400 (joinBands block6528 (joinBands block6656 (joinBands block6784 (joinBands block6912 (joinBands block7040 (joinBands block7168 (joinBands block7296 (joinBands block7424 (joinBands block7552 (joinBands block7680 (joinBands block7808 (joinBands block7936 (block8064)))))))))))))))

end Certificate20
