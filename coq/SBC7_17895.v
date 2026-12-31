(* SBC7_17895.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17895) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17895_00 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_1LE1LE_1LF0LG_1RB0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_1RE1RE_1RF0RG_1LB0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17895_01 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_1LE1LE_1LF0LG_1RB1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_1RE1RE_1RF0RG_1LB1LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17895_02 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE---_0RF0LG_1LB1LA_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE---_0LF0RG_1RB1RA_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17895_03 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE0RG_0LC0LE_1LA0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE0LG_0RC0RE_1RA0LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17895_04 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE0RG_0LC0LE_1LA0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE0LG_0RC0RE_1RA0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17895_05 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1RG_0LC0LE_1LA0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1LG_0RC0RE_1RA0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17895_06 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0LC_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0RC_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17895_07 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0LG_1LC0LF_0LC---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0RG_1RC0RF_0RC---_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17895_08 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0LG_1LC0LF_0LC---_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0RG_1RC0RF_0RC---_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17895_09 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0LG_1LC0LF_0LC---_0RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0RG_1RC0RF_0RC---_0LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17895_10 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0LG_1LC1LF_1RD---_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0RG_1RC1RF_1LD---_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17895_11 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0LG_1LC1LF_1RD---_0RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0RG_1RC1RF_1LD---_0LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17895_12 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RG_1LC0LF_0LG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LG_1RC0RF_0RG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17895_13 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE1LB_1LC0LF_0LG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE1RB_1RC0RF_0RG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17895_14 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE1LB_1LC0LF_0LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE1RB_1RC0RF_0RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
