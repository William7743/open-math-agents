import Certificate20Base

namespace Certificate20

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem block2048 : Band 2048 2176 :=
  checkedBand 2048 128 (by decide +kernel)

private theorem block2176 : Band 2176 2304 :=
  checkedBand 2176 128 (by decide +kernel)

private theorem block2304 : Band 2304 2432 :=
  checkedBand 2304 128 (by decide +kernel)

private theorem block2432 : Band 2432 2560 :=
  checkedBand 2432 128 (by decide +kernel)

private theorem block2560 : Band 2560 2688 :=
  checkedBand 2560 128 (by decide +kernel)

private theorem block2688 : Band 2688 2816 :=
  checkedBand 2688 128 (by decide +kernel)

private theorem block2816 : Band 2816 2944 :=
  checkedBand 2816 128 (by decide +kernel)

private theorem block2944 : Band 2944 3072 :=
  checkedBand 2944 128 (by decide +kernel)

private theorem block3072 : Band 3072 3200 :=
  checkedBand 3072 128 (by decide +kernel)

private theorem block3200 : Band 3200 3328 :=
  checkedBand 3200 128 (by decide +kernel)

private theorem block3328 : Band 3328 3456 :=
  checkedBand 3328 128 (by decide +kernel)

private theorem block3456 : Band 3456 3584 :=
  checkedBand 3456 128 (by decide +kernel)

private theorem block3584 : Band 3584 3712 :=
  checkedBand 3584 128 (by decide +kernel)

private theorem block3712 : Band 3712 3840 :=
  checkedBand 3712 128 (by decide +kernel)

private theorem block3840 : Band 3840 3968 :=
  checkedBand 3840 128 (by decide +kernel)

private theorem block3968 : Band 3968 4096 :=
  checkedBand 3968 128 (by decide +kernel)

theorem part01 : Band 2048 4096 :=
  joinBands block2048 (joinBands block2176 (joinBands block2304 (joinBands block2432 (joinBands block2560 (joinBands block2688 (joinBands block2816 (joinBands block2944 (joinBands block3072 (joinBands block3200 (joinBands block3328 (joinBands block3456 (joinBands block3584 (joinBands block3712 (joinBands block3840 (block3968)))))))))))))))

end Certificate20
