(* SBC7_14685.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14685) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14685_00 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1LG_0LE1RE_1LF0RG_1RD0LC_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G C G [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14685_01 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1RE_1LE1RF_0LF0RA_1RG0LC_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14685_02 : ~halts (TM_from_str "1RB0RC_1RC---_1LA1LD_0LE0RD_1RB1LF_0LG0LB_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RA1RD_0RE0LD_1LB1RF_0RG0RB_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14685_03 : ~halts (TM_from_str "1RB0RC_1RC---_1LA1LD_0LE0RD_1RB1LF_0LG1LB_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RA1RD_0RE0LD_1LB1RF_0RG1RB_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14685_04 : ~halts (TM_from_str "1RB0RC_1RC---_1LA1LD_0LE0RD_1RG1LF_0LG0LB_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RA1RD_0RE0LD_1LG1RF_0RG0RB_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14685_05 : ~halts (TM_from_str "1RB0RC_1RC---_1LA1LD_0LE0RD_1RG1LF_0LG1LB_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RA1RD_0RE0LD_1LG1RF_0RG1RB_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14685_06 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RE_0LE1RA_0RG0LF_0RC1RD_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14685_07 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RG_1LF0RE_0RC0LE_1RA1RE_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14685_08 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0LD_1LE0RG_1RA0LF_1LE1RD_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14685_09 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0LE_0LE0RG_1LF1RE_1RA0LE_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14685_10 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0LF_1LE0RG_1RA0LF_1LE1RD_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14685_11 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0RC_1LE0LG_0LA0LF_1LD0RB_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1LD0LC_1RE0RG_0RA0RF_1RD0LB_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14685_12 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0RC_1LE1RG_1RA1LF_0LD0LG_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14685_13 : ~halts (TM_from_str "1RB0RC_1RC0LA_0RD0LF_1RE---_1LC0RA_0LG0LC_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14685_14 : ~halts (TM_from_str "1RB0RC_1RC0LA_0RD0LF_1RE---_1LC0RA_0LG0RF_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
