(* SBC7_12641.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12641) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12641_00 : ~halts (TM_from_str "1RB1RF_0LB0RC_1LD1RE_1LA0RF_0RD1RG_0RC0LF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12641_01 : ~halts (TM_from_str "1RB1RF_0LB0RC_1LD1RE_1LA0RF_0RD1RG_0RC0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12641_02 : ~halts (TM_from_str "1RB1RF_0LB0RC_1LD1RE_1LA0RG_0RD0LA_0LE0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12641_03 : ~halts (TM_from_str "1RB1RF_0LB1LC_0LD---_1RE0LE_0RA0LC_0RG---_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12641_04 : ~halts (TM_from_str "1RB1RF_0LB1RC_1LD0RF_0LE1LD_1RA0LF_1RG0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12641_05 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0RG_1RA0RC_0RG0RA_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12641_06 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LC_1RE0LE_0RA0LC_1LA0RG_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12641_07 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LG_1RA0RG_0RC0RA_0LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_12641_08 : ~halts (TM_from_str "1RB1RF_0LC0LA_1LE1RD_0RC---_0LF0LA_0RG0LC_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12641_09 : ~halts (TM_from_str "1RB1RF_0LC0LA_1LE1RD_0RE1RE_1LA0RG_0RC0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12641_10 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LA1LA_1RE---_1LA0LA_0RG1LE_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_12641_11 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LD1LC_1RA1RF_1RA0LB_0RE0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12641_12 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RG_0LE0LF_1RC0LE_1RG0RC_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12641_13 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1LE_1RC0LG_1RA0RA_1RD0RE_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12641_14 : ~halts (TM_from_str "1RB1RF_0RC0LA_0RD---_1LE1RG_1LA0RC_0RD0LF_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
