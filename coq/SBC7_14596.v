(* SBC7_14596.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14596) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14596_00 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LE_0LC0RF_1LC1RE_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14596_01 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LE_0LC1RF_1LC1RE_1RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14596_02 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LE_1LC1RF_0LB1LE_---0RA_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14596_03 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LE_1LC1RF_0LB1LE_---0RA_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14596_04 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LE_1LC1RF_0LB1LE_---1LB_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14596_05 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0RA_1RE0LF_1LD---_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14596_06 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0LG_1LE0RF_0RD1LG_1RD1LF_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD0RG_1RE0LF_0LD1RG_1LD1RF_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14596_07 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RE_1RE0LE_0RF0LB_1LC1RG_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14596_08 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RG_1LE1RF_0LF0RC_1RG0LG_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14596_09 : ~halts (TM_from_str "1RB0RC_0LA---_0LD1RB_1RE1LG_0RF0LC_1LC0RC_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD1LB_1LE1RG_0LF0RC_1RC0LC_0RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14596_10 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LC_1LE1RG_0LF0RB_1RC0LC_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14596_11 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LC_1LE1RG_0LF0RB_1RC0LC_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14596_12 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE1LF_0LF0RF_1RC1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD0RE_1RE1RF_0RF0LF_1LC1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14596_13 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE1RF_0LF0RA_1RC0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14596_14 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE1RF_0LF0RG_1RC1RD_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
