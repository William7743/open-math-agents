import Certificate20Base

namespace Certificate20

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem block12288 : Band 12288 12416 :=
  checkedBand 12288 128 (by decide +kernel)

private theorem block12416 : Band 12416 12544 :=
  checkedBand 12416 128 (by decide +kernel)

private theorem block12544 : Band 12544 12672 :=
  checkedBand 12544 128 (by decide +kernel)

private theorem block12672 : Band 12672 12800 :=
  checkedBand 12672 128 (by decide +kernel)

private theorem block12800 : Band 12800 12928 :=
  checkedBand 12800 128 (by decide +kernel)

private theorem block12928 : Band 12928 13056 :=
  checkedBand 12928 128 (by decide +kernel)

private theorem block13056 : Band 13056 13184 :=
  checkedBand 13056 128 (by decide +kernel)

private theorem block13184 : Band 13184 13312 :=
  checkedBand 13184 128 (by decide +kernel)

private theorem block13312 : Band 13312 13440 :=
  checkedBand 13312 128 (by decide +kernel)

private theorem block13440 : Band 13440 13568 :=
  checkedBand 13440 128 (by decide +kernel)

private theorem block13568 : Band 13568 13696 :=
  checkedBand 13568 128 (by decide +kernel)

private theorem block13696 : Band 13696 13824 :=
  checkedBand 13696 128 (by decide +kernel)

private theorem block13824 : Band 13824 13952 :=
  checkedBand 13824 128 (by decide +kernel)

private theorem block13952 : Band 13952 14080 :=
  checkedBand 13952 128 (by decide +kernel)

private theorem block14080 : Band 14080 14208 :=
  checkedBand 14080 128 (by decide +kernel)

private theorem block14208 : Band 14208 14336 :=
  checkedBand 14208 128 (by decide +kernel)

theorem part06 : Band 12288 14336 :=
  joinBands block12288 (joinBands block12416 (joinBands block12544 (joinBands block12672 (joinBands block12800 (joinBands block12928 (joinBands block13056 (joinBands block13184 (joinBands block13312 (joinBands block13440 (joinBands block13568 (joinBands block13696 (joinBands block13824 (joinBands block13952 (joinBands block14080 (block14208)))))))))))))))

end Certificate20
