import Certificate20Base

namespace Certificate20

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem block16384 : Band 16384 16512 :=
  checkedBand 16384 128 (by decide +kernel)

private theorem block16512 : Band 16512 16640 :=
  checkedBand 16512 128 (by decide +kernel)

private theorem block16640 : Band 16640 16768 :=
  checkedBand 16640 128 (by decide +kernel)

private theorem block16768 : Band 16768 16896 :=
  checkedBand 16768 128 (by decide +kernel)

private theorem block16896 : Band 16896 17024 :=
  checkedBand 16896 128 (by decide +kernel)

private theorem block17024 : Band 17024 17152 :=
  checkedBand 17024 128 (by decide +kernel)

private theorem block17152 : Band 17152 17280 :=
  checkedBand 17152 128 (by decide +kernel)

private theorem block17280 : Band 17280 17408 :=
  checkedBand 17280 128 (by decide +kernel)

private theorem block17408 : Band 17408 17536 :=
  checkedBand 17408 128 (by decide +kernel)

private theorem block17536 : Band 17536 17664 :=
  checkedBand 17536 128 (by decide +kernel)

private theorem block17664 : Band 17664 17792 :=
  checkedBand 17664 128 (by decide +kernel)

private theorem block17792 : Band 17792 17920 :=
  checkedBand 17792 128 (by decide +kernel)

private theorem block17920 : Band 17920 18048 :=
  checkedBand 17920 128 (by decide +kernel)

private theorem block18048 : Band 18048 18176 :=
  checkedBand 18048 128 (by decide +kernel)

private theorem block18176 : Band 18176 18304 :=
  checkedBand 18176 128 (by decide +kernel)

private theorem block18304 : Band 18304 18432 :=
  checkedBand 18304 128 (by decide +kernel)

theorem part08 : Band 16384 18432 :=
  joinBands block16384 (joinBands block16512 (joinBands block16640 (joinBands block16768 (joinBands block16896 (joinBands block17024 (joinBands block17152 (joinBands block17280 (joinBands block17408 (joinBands block17536 (joinBands block17664 (joinBands block17792 (joinBands block17920 (joinBands block18048 (joinBands block18176 (block18304)))))))))))))))

end Certificate20
