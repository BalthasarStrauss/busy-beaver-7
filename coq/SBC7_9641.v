(* SBC7_9641.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9641) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_9641_00 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RB_0LA1RA_1RE0LF_1LD0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_9641_01 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RB_0LA1RA_1RE0LF_1LE0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_9641_02 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RB_0LA1RG_1RE0LF_1LE0LA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=110110 d1a=11 *)
Lemma sbc7_9641_03 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RC_0RE0RG_1LF1RF_0LA0LB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=110110 d1a=11 *)
Lemma sbc7_9641_04 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RC_0RE0RG_1LF1RF_0LA0LB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_9641_05 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RE_1LE0RB_0LB0LA_0RG---_0LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_9641_06 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RE_1LE0RB_0LB0LA_0RG---_0LG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_9641_07 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RE_1LE0RB_0LB0LA_1LG---_0LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_9641_08 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RE_1LE0RB_0LB0LA_1RG---_0LE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_9641_09 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RE_1LE0RB_0LB0LA_1RG---_0LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_9641_10 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RE_1LE0RB_0LB0LA_1RG---_0LG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_9641_11 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RE_1LE0RB_0LB0LA_1RG---_1LE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_9641_12 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RE_1LE0RB_0LB0LA_1RG---_1LG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_9641_13 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD1LA_0LC---_0LC1LF_0RB0RG_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_9641_14 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD1LA_0LC---_0LC1LF_0RB0RG_1RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.
