(* SBC7_13514.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13514) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13514_00 : ~halts (TM_from_str "1RB0LC_1LC---_1RF1LD_0LE0RG_0RB0LG_0RD1LA_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_1LF1RD_0RE0LG_0LB0RG_0LD1RA_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13514_01 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LD0RC_1RE1LF_0RB---_1LG---_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RD0LC_1LE1RF_0LB---_1RG---_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13514_02 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LD0RC_1RE1LF_0RB---_1LG0LE_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RD0LC_1LE1RF_0LB---_1RG0RE_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13514_03 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LD0RC_1RE1LF_0RB---_1LG0LE_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RD0LC_1LE1RF_0LB---_1RG0RE_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13514_04 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LD0RC_1RE1LF_0RB0LA_1LG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RD0LC_1LE1RF_0LB0RA_1RG---_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13514_05 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LD0RC_1RE1LF_0RB0RG_0LE1LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RD0LC_1LE1RF_0LB0LG_0RE1RE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13514_06 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LD0RC_1RE1LF_0RB1LA_1LG---_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RD0LC_1LE1RF_0LB1RA_1RG---_1RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13514_07 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LD0RC_1RE1LF_0RB1LG_0LE0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RD0LC_1LE1RF_0LB1RG_0RE0RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13514_08 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LD0RC_1RE1LF_0RB1LG_0LE0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RD0LC_1LE1RF_0LB1RG_0RE0LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13514_09 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LD0RC_1RE1LF_0RB1LG_0LE0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RD0LC_1LE1RF_0LB1RG_0RE0LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13514_10 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LD0RC_1RE1LF_0RB1LG_0LE1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RD0LC_1LE1RF_0LB1RG_0RE1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13514_11 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LD0RC_1RE1LF_0RB1LG_0LE1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RD0LC_1LE1RF_0LB1RG_0RE1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13514_12 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LD0RC_1RE1LF_0RB1RG_0LE1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RD0LC_1LE1RF_0LB1LG_0RE1RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13514_13 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LD0RC_1RE1LF_0RB1RG_0LE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RD0LC_1LE1RF_0LB1LG_0RE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13514_14 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LF1LD_0RE---_1LG0RC_1RD1LE_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RF1RD_0LE---_1RG0LC_1LD1RE_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
