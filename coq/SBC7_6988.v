(* SBC7_6988.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6988) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6988_00 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF1RG_1LC1RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6988_01 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1RF1LG_0LE---_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6988_02 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1RF1LG_0LE---_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6988_03 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LG_0LF---_0LG1LA_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6988_04 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LG_0LF---_0LG1LA_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6988_05 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LG_0LF---_0LG1LA_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6988_06 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LG_0LF---_0LG1LA_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6988_07 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LG_0LF---_0LG1LA_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6988_08 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LG_0LF---_0LG1LA_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6988_09 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LG_0LF---_0LG1RA_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6988_10 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LG_0LF---_0LG1RA_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6988_11 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LG_0LF---_0LG1RA_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6988_12 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LG_0LF---_0LG1RA_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6988_13 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LG_0LF---_0LG1RA_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6988_14 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LG_0LF---_0LG1RA_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
