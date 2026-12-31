(* SBC7_16202.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16202) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16202_00 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0LF_0LA---_0LB1LG_0RG0RC_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0RF_0RA---_0RB1RG_0LG0LC_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16202_01 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0LF_0LA0LF_0LB0RC_0RG---_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0RF_0RA0RF_0RB0LC_0LG---_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16202_02 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0LF_0LA0LF_0LB1LB_0RG---_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0RF_0RA0RF_0RB1RB_0LG---_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16202_03 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0LF_0LA0LF_0LB1LD_0RG---_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0RF_0RA0RF_0RB1RD_0LG---_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16202_04 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0LF_0LA0LF_0LB1LG_0RG---_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0RF_0RA0RF_0RB1RG_0LG---_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16202_05 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0LF_0LA0RD_0LB0LF_1RC0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0RF_0RA0LD_0RB0RF_1LC0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16202_06 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0LF_0LA0RD_0LB0LG_1RC0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0RF_0RA0LD_0RB0RG_1LC0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16202_07 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0LF_0LA0RD_0LB0LG_1RC0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0RF_0RA0LD_0RB0RG_1LC0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16202_08 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0LF_0LA0RD_0LB0RD_1RC0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0RF_0RA0LD_0RB0LD_1LC0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16202_09 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0LF_0LA0RD_0LB1LB_1RC0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0RF_0RA0LD_0RB1RB_1LC0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16202_10 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0LF_0LA0RD_0LB1LD_0RG---_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0RF_0RA0LD_0RB1RD_0LG---_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16202_11 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0LF_0LA0RD_0LB1LG_1RC0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0RF_0RA0LD_0RB1RG_1LC0RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16202_12 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0LF_0LA0RD_0LB1LG_1RC0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0RF_0RA0LD_0RB1RG_1LC0RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16202_13 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0LF_0LA0RD_0LB1LG_1RC0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0RF_0RA0LD_0RB1RG_1LC0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16202_14 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0LF_0LA0RD_0LB1LG_1RC0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0RF_0RA0LD_0RB1RG_1LC0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.
