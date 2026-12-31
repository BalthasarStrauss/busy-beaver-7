(* SBC7_16311.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16311) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16311_00 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_0RF0LA_0LB1LD_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_0LF0RA_0RB1RD_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16311_01 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_0RF0LA_0LB1LG_---1RB_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_0LF0RA_0RB1RG_---1LB_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16311_02 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_0RG0LA_0LB0LC_---1RB_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_0LG0RA_0RB0RC_---1LB_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16311_03 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_0RG0LA_0LB0RF_0LD0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_0LG0RA_0RB0LF_0RD0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16311_04 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_0RG0LA_0LB1LB_0LD0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_0LG0RA_0RB1RB_0RD0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16311_05 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_0RG0LA_0LB1LC_---0RG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_0LG0RA_0RB1RC_---0LG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16311_06 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_0RG0LA_0LB1LF_0LD0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_0LG0RA_0RB1RF_0RD0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16311_07 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_0RG0LA_0LB1LG_0LD0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_0LG0RA_0RB1RG_0RD0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16311_08 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_0RG0LA_0LB1RC_0LD0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_0LG0RA_0RB1LC_0RD0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16311_09 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_1LE0LA_0LB1LC_---0RG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_1RE0RA_0RB1RC_---0LG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16311_10 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_1LE0LA_0LB1LC_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_1RE0RA_0RB1RC_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16311_11 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_1RB0LA_0LB0RF_0LD0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_1LB0RA_0RB0LF_0RD0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16311_12 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_1RB0LA_0LB1LB_0LD0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_1LB0RA_0RB1RB_0RD0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16311_13 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_1RB0LA_0LB1LC_---0RG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_1LB0RA_0RB1RC_---0LG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16311_14 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_1RB0LA_0LB1LC_---1RB_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_1LB0RA_0RB1RC_---1LB_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
