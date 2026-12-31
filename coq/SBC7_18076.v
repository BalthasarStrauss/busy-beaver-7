(* SBC7_18076.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18076) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18076_00 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RA_0LF0LE_0RF0LC_1RF0RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_18076_01 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0RB_1RE1RA_0LF0RB_0LB0LA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18076_02 : ~halts (TM_from_str "1RB0LB_1RC1LA_0RD---_1LA1LE_1LF1RG_1RE0RD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18076_03 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD---_1RE1LD_0LB1RF_1RA0RG_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18076_04 : ~halts (TM_from_str "1RB0LB_1RC1LD_0LB---_1LE0LB_1RF0RB_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18076_05 : ~halts (TM_from_str "1RB0LB_1RC1RF_1LD1RE_0RA0LA_0RC0RG_1LA---_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18076_06 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0RA_0LF0LE_0RF0LC_1RF0RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18076_07 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LC_1RE1RF_1RF0RF_0LF1RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18076_08 : ~halts (TM_from_str "1RB0LC_0LA---_0RD0LG_1LE0RA_1RF0LB_1RD0RG_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18076_09 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1LB_1LE1RG_0LF0RC_1RC0RB_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18076_10 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LC_1RE0LC_1RF0RF_1RG1LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18076_11 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LE_0RE0LB_0RF0LE_1RG0RE_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18076_12 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LD_1LE1LG_1RA0RF_0RE1RE_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18076_13 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LE_1RA0RG_1LD1LF_1RG1RC_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18076_14 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE1RE_1RA0RD_1LE1LG_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
