import OMAStatements.S_mo_342000

theorem OMA.solution : type_of% @OMA.S_mo_342000.main := by
  constructor
  · intro n hn3 hn100 hodd
    interval_cases n
    · exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨3, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨1, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨1, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨1, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨3, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨1, 24, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨1, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨2, 27, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨5, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨4, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨2, 33, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨1, 36, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨2, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨1, 40, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨3, 40, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨4, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨2, 45, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨2, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨5, 46, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨4, 49, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨1, 54, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨1, 56, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨2, 57, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨3, 58, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨5, 58, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨3, 62, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨1, 66, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨2, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨6, 65, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨3, 70, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨1, 74, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨5, 72, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨4, 75, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨5, 76, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨4, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨1, 84, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨2, 85, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨2, 87, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨1, 90, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨4, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨1, 94, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨2, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨2, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro a ha0 ha50
    interval_cases a
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨6, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨10, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num⟩
