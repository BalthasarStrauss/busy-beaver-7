(* SBC7_20067.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20067) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20067_00 : ~halts (TM_from_str "1RB1RB_1RC1LE_1LD0RA_1LA0LD_---0LF_1LG0LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RE_1RD0LA_1RA0RD_---0RF_1RG0RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20067_01 : ~halts (TM_from_str "1RB1RB_1RC1LE_1LD0RA_1LA0LD_---0LF_1LG0LB_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RE_1RD0LA_1RA0RD_---0RF_1RG0RB_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20067_02 : ~halts (TM_from_str "1RB1RB_1RC1LE_1LD0RA_1LE0LD_0LA0LF_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RE_1RD0LA_1RE0RD_0RA0RF_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20067_03 : ~halts (TM_from_str "1RB1RB_1RC1LE_1LD0RA_1LE0LD_0LA0LF_0LG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RE_1RD0LA_1RE0RD_0RA0RF_0RG0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20067_04 : ~halts (TM_from_str "1RB1RB_1RC1LE_1LD0RA_1LE0LD_0LA0LF_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RE_1RD0LA_1RE0RD_0RA0RF_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20067_05 : ~halts (TM_from_str "1RB1RB_1RC1LE_1LD0RA_1LE0LD_0LA0LF_1LC0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RE_1RD0LA_1RE0RD_0RA0RF_1RC0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20067_06 : ~halts (TM_from_str "1RB1RB_1RC1LE_1LD0RA_1LE0LD_0LA0LF_1LG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RE_1RD0LA_1RE0RD_0RA0RF_1RG0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20067_07 : ~halts (TM_from_str "1RB1RB_1RC1LE_1LD0RA_1LE0LD_0LF0LG_1LB---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RE_1RD0LA_1RE0RD_0RF0RG_1RB---_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20067_08 : ~halts (TM_from_str "1RB1RB_1RC1LE_1LD0RA_1LE0LD_0LF0LG_1RB---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RE_1RD0LA_1RE0RD_0RF0RG_1LB---_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20067_09 : ~halts (TM_from_str "1RB1RB_1RC1LF_1LD0RA_---0LE_1LF0LE_0LA0LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RF_1RD0LA_---0RE_1RF0RE_0RA0RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20067_10 : ~halts (TM_from_str "1RB1RB_1RC1LF_1LD0RA_---0LE_1LF0LE_0LA0LG_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RF_1RD0LA_---0RE_1RF0RE_0RA0RG_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20067_11 : ~halts (TM_from_str "1RB1RB_1RC1LF_1LD0RA_1LB0LE_1LA0LE_---0LG_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RF_1RD0LA_1RB0RE_1RA0RE_---0RG_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20067_12 : ~halts (TM_from_str "1RB1RB_1RC1LF_1LD0RA_1LE0LD_0LA1RB_---0LG_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RF_1RD0LA_1RE0RD_0RA1LB_---0RG_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20067_13 : ~halts (TM_from_str "1RB1RB_1RC1LF_1LD0RA_1RC0LE_1LA0LE_---0LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RF_1RD0LA_1LC0RE_1RA0RE_---0RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20067_14 : ~halts (TM_from_str "1RB1RB_1RC1LF_1LD0RA_1RC0LE_1LA0LE_---0LG_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RF_1RD0LA_1LC0RE_1RA0RE_---0RG_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
