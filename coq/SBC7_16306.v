(* SBC7_16306.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16306) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16306_00 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_1LF0LA_0LB0LG_0LA0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_1RF0RA_0RB0RG_0RA0LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16306_01 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_1LF0LA_0LB0LG_0LA0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_1RF0RA_0RB0RG_0RA0LF_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16306_02 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_1LG0LA_0LB0LD_0LA0RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_1RG0RA_0RB0RD_0RA0LF_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16306_03 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_1LG0LA_0LB1LD_0LA0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_1RG0RA_0RB1RD_0RA0LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16306_04 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_1LG0LA_0LB1LD_0LA0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_1RG0RA_0RB1RD_0RA0LF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16306_05 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_1LG0LA_0LB1LD_0LA0RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_1RG0RA_0RB1RD_0RA0LF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16306_06 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_1LG0LA_0LB1LD_0LA0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_1RG0RA_0RB1RD_0RA0LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16306_07 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_1RA0LA_0LB1LG_0LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_1LA0RA_0RB1RG_0RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16306_08 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_1RB0LA_0LB1LG_0LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_1LB0RA_0RB1RG_0RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16306_09 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_1RB0LA_0LB1LG_0LA0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_1LB0RA_0RB1RG_0RA0LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16306_10 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_1RC0LA_0LB0LG_0LA0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_1LC0RA_0RB0RG_0RA0LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16306_11 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_1RF0LA_0LB0LG_0LA0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_1LF0RA_0RB0RG_0RA0LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16306_12 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LG_---0RE_0LB1LF_0LA---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RG_---0LE_0RB1RF_0RA---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16306_13 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LG_0RF0RE_0LB1LF_0LA---_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RG_0LF0LE_0RB1RF_0RA---_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16306_14 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LG_1RB0RE_0LB1LF_0LA---_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RG_1LB0LE_0RB1RF_0RA---_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
