(* SBC7_6432.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6432) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6432_00 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RC_0RE0RA_1LF1LF_1LB0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6432_01 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RC_0RE0RA_1LF1LF_1LB0LG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6432_02 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RC_0RE0RA_1LF1LF_1LB0RG_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6432_03 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RC_0RE0RA_1LF1LF_1LB1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6432_04 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RC_0RE1LF_1LF1LF_1LB1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6432_05 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RC_1LB0RG_0LA0RF_0LD---_1LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6432_06 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RC_1LB0RG_0LA0RF_0LG---_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6432_07 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RC_1LB0RG_0LA0RF_0LG---_1LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6432_08 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RC_1LB0RG_0LA1RE_0LD---_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6432_09 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RC_1LB0RG_0LA1RE_0LG---_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6432_10 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RC_1LB0RG_0LA1RF_0LG---_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6432_11 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RC_1LB0RG_0LA1RF_0LG---_1LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6432_12 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RD_0LE---_1RF1LB_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6432_13 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RF_0LE---_1RF1LB_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6432_14 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD1LA_0LE---_1RF1LB_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
