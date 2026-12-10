import Certificate20Base

namespace Certificate20

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem block10240 : Band 10240 10368 :=
  checkedBand 10240 128 (by decide +kernel)

private theorem block10368 : Band 10368 10496 :=
  checkedBand 10368 128 (by decide +kernel)

private theorem block10496 : Band 10496 10624 :=
  checkedBand 10496 128 (by decide +kernel)

private theorem block10624 : Band 10624 10752 :=
  checkedBand 10624 128 (by decide +kernel)

private theorem block10752 : Band 10752 10880 :=
  checkedBand 10752 128 (by decide +kernel)

private theorem block10880 : Band 10880 11008 :=
  checkedBand 10880 128 (by decide +kernel)

private theorem block11008 : Band 11008 11136 :=
  checkedBand 11008 128 (by decide +kernel)

private theorem block11136 : Band 11136 11264 :=
  checkedBand 11136 128 (by decide +kernel)

private theorem block11264 : Band 11264 11392 :=
  checkedBand 11264 128 (by decide +kernel)

private theorem block11392 : Band 11392 11520 :=
  checkedBand 11392 128 (by decide +kernel)

private theorem block11520 : Band 11520 11648 :=
  checkedBand 11520 128 (by decide +kernel)

private theorem block11648 : Band 11648 11776 :=
  checkedBand 11648 128 (by decide +kernel)

private theorem block11776 : Band 11776 11904 :=
  checkedBand 11776 128 (by decide +kernel)

private theorem block11904 : Band 11904 12032 :=
  checkedBand 11904 128 (by decide +kernel)

private theorem block12032 : Band 12032 12160 :=
  checkedBand 12032 128 (by decide +kernel)

private theorem block12160 : Band 12160 12288 :=
  checkedBand 12160 128 (by decide +kernel)

theorem part05 : Band 10240 12288 :=
  joinBands block10240 (joinBands block10368 (joinBands block10496 (joinBands block10624 (joinBands block10752 (joinBands block10880 (joinBands block11008 (joinBands block11136 (joinBands block11264 (joinBands block11392 (joinBands block11520 (joinBands block11648 (joinBands block11776 (joinBands block11904 (joinBands block12032 (block12160)))))))))))))))

end Certificate20
