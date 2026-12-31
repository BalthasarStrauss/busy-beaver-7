(* SBC7_16085.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16085) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16085_00 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LD_0LG1LB_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RD_0RG1RB_1LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16085_01 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LD_0RG0RD_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RD_0LG0LD_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16085_02 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LD_0RG0RD_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RD_0LG0LD_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16085_03 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LD_0RG0RF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RD_0LG0LF_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16085_04 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LD_0RG0RF_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RD_0LG0LF_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16085_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LD_0RG1LB_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RD_0LG1RB_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F E [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16085_06 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LD_0RG1RB_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RD_0LG1LB_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16085_07 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LD_0RG1RB_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RD_0LG1LB_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16085_08 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LF_0LA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RF_0RA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16085_09 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LF_0LA1LG_0RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RF_0RA1RG_0LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16085_10 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LF_0RG0RD_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RF_0LG0LD_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16085_11 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LF_0RG0RD_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RF_0LG0LD_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16085_12 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LG_0LA0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RG_0RA0LD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16085_13 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LG_0LA0RD_0RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RG_0RA0LD_0LG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16085_14 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LG_0LA0RD_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RG_0RA0LD_0LG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
