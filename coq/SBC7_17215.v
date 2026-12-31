(* SBC7_17215.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17215) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17215_00 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LB0RA_0RA1LE_1LB0LB_0RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17215_01 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LB0RE_1LE1LB_1RA1LE_1RG0RA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17215_02 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LB0RE_1RE1LD_1RG0LF_0RG0RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17215_03 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LB1RE_1LB1RD_1RF---_0RB0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17215_04 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LB1RE_1LB1RD_1RF---_0RB0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17215_05 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LB1RF_0LE1LD_1RB1LD_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17215_06 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LD---_0LF0LE_0RA1LD_1RG1LD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17215_07 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LD---_0RA1LE_0LF0LD_1RG1LE_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17215_08 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LD---_0RA1LE_0LF0LD_1RG1RC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17215_09 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LD---_0RA1LE_0LF0LD_1RG1RC_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17215_10 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LD---_0RA1RE_0LF0LD_1RG1LE_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17215_11 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LD---_1RE1LD_1RA1LB_0RA0RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17215_12 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LD---_1RE1LD_1RA1LB_0RA0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17215_13 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LD0RG_1RG1RE_0LF0LG_0RC1LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17215_14 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LD1RE_1LB1RD_1RA1RG_---0RE_0LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
