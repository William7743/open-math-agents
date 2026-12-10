import Certificate20Base

namespace Certificate20

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem block14336 : Band 14336 14464 :=
  checkedBand 14336 128 (by decide +kernel)

private theorem block14464 : Band 14464 14592 :=
  checkedBand 14464 128 (by decide +kernel)

private theorem block14592 : Band 14592 14720 :=
  checkedBand 14592 128 (by decide +kernel)

private theorem block14720 : Band 14720 14848 :=
  checkedBand 14720 128 (by decide +kernel)

private theorem block14848 : Band 14848 14976 :=
  checkedBand 14848 128 (by decide +kernel)

private theorem block14976 : Band 14976 15104 :=
  checkedBand 14976 128 (by decide +kernel)

private theorem block15104 : Band 15104 15232 :=
  checkedBand 15104 128 (by decide +kernel)

private theorem block15232 : Band 15232 15360 :=
  checkedBand 15232 128 (by decide +kernel)

private theorem block15360 : Band 15360 15488 :=
  checkedBand 15360 128 (by decide +kernel)

private theorem block15488 : Band 15488 15616 :=
  checkedBand 15488 128 (by decide +kernel)

private theorem block15616 : Band 15616 15744 :=
  checkedBand 15616 128 (by decide +kernel)

private theorem block15744 : Band 15744 15872 :=
  checkedBand 15744 128 (by decide +kernel)

private theorem block15872 : Band 15872 16000 :=
  checkedBand 15872 128 (by decide +kernel)

private theorem block16000 : Band 16000 16128 :=
  checkedBand 16000 128 (by decide +kernel)

private theorem block16128 : Band 16128 16256 :=
  checkedBand 16128 128 (by decide +kernel)

private theorem block16256 : Band 16256 16384 :=
  checkedBand 16256 128 (by decide +kernel)

theorem part07 : Band 14336 16384 :=
  joinBands block14336 (joinBands block14464 (joinBands block14592 (joinBands block14720 (joinBands block14848 (joinBands block14976 (joinBands block15104 (joinBands block15232 (joinBands block15360 (joinBands block15488 (joinBands block15616 (joinBands block15744 (joinBands block15872 (joinBands block16000 (joinBands block16128 (block16256)))))))))))))))

end Certificate20
