(* SBC7_15256.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15256) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15256_00 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RE_---0LE_0RG1LF_0RA1RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15256_01 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LC1RD_0RE0LA_0RF0RE_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15256_02 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LC1RD_0RE0LA_0RG0RF_0LD---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15256_03 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LD0RF_0LA0LE_1LC0LG_0LA0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RD_1RD0LF_0RA0RE_1RC0RG_0RA0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=111 d1a=11 *)
Lemma sbc7_15256_04 : ~halts (TM_from_str "1RB1LA_0RC1LD_1RD---_0RE0LG_1RF0RF_0LA1RG_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15256_05 : ~halts (TM_from_str "1RB1LA_0RC1LD_1RD1LA_1LC0RE_---1RF_0RG0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15256_06 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0LE_0LA0RB_0RG0LF_1LC0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0RE_0RA0LB_0LG0RF_1RC0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15256_07 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0LG_0LA0RB_0RD0LF_1LC0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0RG_0RA0LB_0LD0RF_1RC0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15256_08 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RD_0LA0RB_---0LF_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LD_0RA0LB_---0RF_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15256_09 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RD_0LA0RB_---0LF_1LC1LG_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LD_0RA0LB_---0RF_1RC1RG_0LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15256_10 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RD_0LA0RB_---0LF_1LG0LD_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LD_0RA0LB_---0RF_1RG0RD_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15256_11 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RD_0LA0RB_0LD0LF_1LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LD_0RA0LB_0RD0RF_1RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15256_12 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RD_0LA0RB_0LF0RB_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LD_0RA0LB_0RF0LB_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15256_13 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RD_0LA0RB_0LG0LF_1LC0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LD_0RA0LB_0RG0RF_1RC0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15256_14 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RD_0LA0RB_0RG0LF_1LC0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LD_0RA0LB_0LG0RF_1RC0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
