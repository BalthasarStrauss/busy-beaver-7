(* SBC7_14273.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14273) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14273_00 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LE_0LE0LC_0LA0RE_0LG1LB_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RE_0RE0RC_0RA0LE_0RG1RB_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14273_01 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LE_0LG0LC_0LA0RE_0LC0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RE_0RG0RC_0RA0LE_0RC0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14273_02 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LE_0LG0LC_0LA0RE_0LC0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RE_0RG0RC_0RA0LE_0RC0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14273_03 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LE_0LG0LC_0LA0RE_0LC1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RE_0RG0RC_0RA0LE_0RC1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14273_04 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LE_0LG0LC_0LA0RF_0LC0RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RE_0RG0RC_0RA0LF_0RC0LG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14273_05 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LE_1RA0LC_0LA0RE_0LG0RE_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RE_1LA0RC_0RA0LE_0RG0LE_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14273_06 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LE_1RA0LC_0LA0RE_0LG1LB_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RE_1LA0RC_0RA0LE_0RG1RB_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14273_07 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LE_1RA0LC_0LA0RE_0LG1RB_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RE_1LA0RC_0RA0LE_0RG1LB_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14273_08 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LG_0LB0LE_1LG1RF_0LC0RB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RG_0RB0RE_1RG1LF_0RC0LB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14273_09 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LG_0LB0LE_1LG1RF_0LC0RG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RG_0RB0RE_1RG1LF_0RC0LG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14273_10 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LG_0LB0LE_1LG1RF_0LC1LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RG_0RB0RE_1RG1LF_0RC1RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14273_11 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LG_0LB0LE_1LG1RF_0LC1RB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RG_0RB0RE_1RG1LF_0RC1LB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14273_12 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LG_0LB0LE_1RF1RF_0LC0RG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RG_0RB0RE_1LF1LF_0RC0LG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14273_13 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LG_0LB0LE_1RF1RF_0LC1LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RG_0RB0RE_1LF1LF_0RC1RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14273_14 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LG_0LB0LE_1RF1RF_0LC1RB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RG_0RB0RE_1LF1LF_0RC1LB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
