(* SBC7_16653.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16653) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16653_00 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD1LE_1RF0LC_0RD1RF_1LG0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16653_01 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD1RE_1RF0LC_0RD1LD_1LC0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16653_02 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD1RE_1RF0LC_1LD1LE_---0RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16653_03 : ~halts (TM_from_str "1RB1RB_1RC0RG_1RD0LE_0LC---_0LF1LE_1RF1RB_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16653_04 : ~halts (TM_from_str "1RB1RB_1RC0RG_1RD0LE_0LC---_0LF1LE_1RG1RB_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16653_05 : ~halts (TM_from_str "1RB1RB_1RC0RG_1RD1RE_0LE0RA_1RF1LE_---0LG_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16653_06 : ~halts (TM_from_str "1RB1RB_1RC0RG_1RD1RF_0LE0RA_---1LC_1LF0LC_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16653_07 : ~halts (TM_from_str "1RB1RB_1RC1LB_0LD0RE_---1RE_1RF1LF_0LB0RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16653_08 : ~halts (TM_from_str "1RB1RB_1RC1LB_1RD0RE_0LB0RF_1RD1LD_0RG1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16653_09 : ~halts (TM_from_str "1RB1RB_1RC1LB_1RD0RE_0LB0RG_0RF1LD_---1LC_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16653_10 : ~halts (TM_from_str "1RB1RB_1RC1LB_1RD0RE_0LB0RG_1RF1LD_---0RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16653_11 : ~halts (TM_from_str "1RB1RB_1RC1LB_1RD1LE_0LB0RG_0LB1RF_---0RC_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16653_12 : ~halts (TM_from_str "1RB1RB_1RC1LC_0LD0RF_1LB0LE_---0RF_1RG1LC_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16653_13 : ~halts (TM_from_str "1RB1RB_1RC1LD_0RD0LG_1LE1LF_0LB0RC_0LA---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RD_0LD0RG_1RE1RF_0RB0LC_0RA---_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_16653_14 : ~halts (TM_from_str "1RB1RB_1RC1LD_1RD---_1LE0RF_0LB1LA_1RB1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.
