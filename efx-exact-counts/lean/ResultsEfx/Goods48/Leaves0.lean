import ResultsEfx.Goods48.Data

namespace ResultsEfx

theorem leafGoods48_0_0 : chunkCount 4 6 (efxGoods VGoods48 4) [0, 0] = 0 := by
  decide +kernel

theorem leafGoods48_0_1 : chunkCount 4 6 (efxGoods VGoods48 4) [0, 1] = 0 := by
  decide +kernel

theorem leafGoods48_0_2 : chunkCount 4 6 (efxGoods VGoods48 4) [0, 2] = 0 := by
  decide +kernel

theorem leafGoods48_0_3 : chunkCount 4 6 (efxGoods VGoods48 4) [0, 3] = 0 := by
  decide +kernel

theorem leafGoods48_1_0 : chunkCount 4 6 (efxGoods VGoods48 4) [1, 0] = 0 := by
  decide +kernel

theorem leafGoods48_1_1 : chunkCount 4 6 (efxGoods VGoods48 4) [1, 1] = 4 := by
  decide +kernel

theorem leafGoods48_1_2 : chunkCount 4 6 (efxGoods VGoods48 4) [1, 2] = 0 := by
  decide +kernel

theorem leafGoods48_1_3 : chunkCount 4 6 (efxGoods VGoods48 4) [1, 3] = 0 := by
  decide +kernel

end ResultsEfx
