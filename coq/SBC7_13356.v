(* SBC7_13356.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13356) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13356_00 : ~halts (TM_from_str "1RB0LC_0LA---_0LD0RE_1RE1RF_0RF0LF_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13356_01 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LB_1RE1LF_0RF0RC_1LG0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD1RB_1LE1RF_0LF0LC_1RG0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_13356_02 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LB_1RE1LF_0RF0RG_1LC0RG_1LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD1RB_1LE1RF_0LF0LG_1RC0LG_1RG1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [0;1] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;1;0;1] [0;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13356_03 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LD_1RE1RA_0RF1LA_0RG0RE_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13356_04 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LD_1RE1RA_0RF1LA_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13356_05 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LE_0RE1LG_1RF1LB_1LC0RF_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD1RE_0LE1RG_1LF1RB_1RC0LF_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F D E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13356_06 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LE_0RE1LG_1RF1LB_1LC0RF_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD1RE_0LE1RG_1LF1RB_1RC0LF_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F D E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13356_07 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LE_1RA1RG_1LF0LC_1RD0RC_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13356_08 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LE_1RE1LG_0RF0RB_1LC0RC_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD1RE_1LE1RG_0LF0LB_1RC0LC_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13356_09 : ~halts (TM_from_str "1RB0LC_0LA---_0RD0LA_1LE1RG_0LF0RC_1RC1LE_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13356_10 : ~halts (TM_from_str "1RB0LC_0LA---_0RD0LC_1LE1RG_0LF0RC_1RC0RB_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13356_11 : ~halts (TM_from_str "1RB0LC_0LA---_0RD0LC_1LE1RG_0LF0RC_1RC0RB_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13356_12 : ~halts (TM_from_str "1RB0LC_0LA---_0RD0LC_1LE1RG_0LF0RC_1RC1RB_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13356_13 : ~halts (TM_from_str "1RB0LC_0LA---_0RD0LC_1LE1RG_0LF0RC_1RC1RB_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13356_14 : ~halts (TM_from_str "1RB0LC_0LA---_0RD0LD_1LE1RG_0LF0RC_1RC1RD_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
