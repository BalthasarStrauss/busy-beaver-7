(* SBC7_6978.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6978) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6978_00 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_0LF---_0LG1LA_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6978_01 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_0LF---_0LG1LA_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6978_02 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_0LF---_0LG1RA_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6978_03 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_0LF---_0LG1RF_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6978_04 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_0LF---_0LG1RG_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6978_05 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_0RF---_0LG1LA_1LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6978_06 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_0RF---_0LG1LA_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6978_07 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_0RF---_0LG1LA_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6978_08 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_0RF---_0LG1LA_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6978_09 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_0RF---_0LG1LA_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6978_10 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_0RF---_0LG1LA_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6978_11 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_0RF---_0LG1LA_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6978_12 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_0RF---_0LG1RA_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6978_13 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_0RF---_0LG1RA_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6978_14 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_0RF---_0LG1RA_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
