(* SBC7_15928.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15928) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15928_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LF_0LB0RG_0RG---_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RF_0RB0LG_0LG---_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15928_01 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LF_0LB0RG_0RG---_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RF_0RB0LG_0LG---_0LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15928_02 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LF_0LB0RG_0RG---_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RF_0RB0LG_0LG---_0LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15928_03 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LF_0LB0RG_0RG---_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RF_0RB0LG_0LG---_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15928_04 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LF_0LB0RG_0RG---_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RF_0RB0LG_0LG---_0LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15928_05 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LF_0LB0RG_0RG---_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RF_0RB0LG_0LG---_0LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15928_06 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LF_0LB0RG_0RG---_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RF_0RB0LG_0LG---_0LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15928_07 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LF_0LB0RG_0RG---_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RF_0RB0LG_0LG---_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15928_08 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LF_0LB0RG_1RG---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RF_0RB0LG_1LG---_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15928_09 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LF_0LB1LB_0RG---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RF_0RB1RB_0LG---_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15928_10 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LF_0LB1LD_0RG---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RF_0RB1RD_0LG---_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15928_11 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LF_0LB1LF_0RG---_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RF_0RB1RF_0LG---_0LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15928_12 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LF_0LB1LF_0RG---_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RF_0RB1RF_0LG---_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15928_13 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LF_0LB1LF_0RG---_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RF_0RB1RF_0LG---_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15928_14 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LF_0LB1LF_0RG---_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RF_0RB1RF_0LG---_0LD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
