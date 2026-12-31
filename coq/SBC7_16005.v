(* SBC7_16005.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16005) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16005_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0LG_0LB0RF_1RA0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA0RG_0RB0LF_1LA0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16005_01 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0LG_0LB0RG_0RD---_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA0RG_0RB0LG_0LD---_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16005_02 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0LG_0LB1LB_0RF0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA0RG_0RB1RB_0LF0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16005_03 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0LG_0LB1LD_0RD---_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA0RG_0RB1RD_0LD---_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16005_04 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0LG_0LB1LF_0RG---_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA0RG_0RB1RF_0LG---_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16005_05 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0LG_0LB1LG_0RD0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA0RG_0RB1RG_0LD0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16005_06 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0LG_0LB1LG_0RD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA0RG_0RB1RG_0LD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16005_07 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0LG_0LB1LG_0RD1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA0RG_0RB1RG_0LD1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16005_08 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0LG_0LB1RC_0RD1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA0RG_0RB1LC_0LD1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16005_09 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0LG_0LB1RC_0RE0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA0RG_0RB1LC_0LE0LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16005_10 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0LG_0LB1RC_0RE0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA0RG_0RB1LC_0LE0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16005_11 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0LG_0LB1RC_0RE0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA0RG_0RB1LC_0LE0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16005_12 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0LG_0LB1RC_0RF0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA0RG_0RB1LC_0LF0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16005_13 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0LG_0LB1RC_1RA0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA0RG_0RB1LC_1LA0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16005_14 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0LG_1RC0LE_0RD0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA0RG_1LC0RE_0LD0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
