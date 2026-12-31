(* SBC7_19444.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19444) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19444_00 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA0LF_0LA0RD_0RG---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA0RF_0RA0LD_0LG---_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19444_01 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA0LF_0LA0RD_1RF0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA0RF_0RA0LD_1LF0RB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19444_02 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA0LF_0LA0RE_0RA---_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA0RF_0RA0LE_0LA---_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19444_03 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA0LF_0LA0RE_0RA---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA0RF_0RA0LE_0LA---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19444_04 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA0LF_0LA0RE_0RG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA0RF_0RA0LE_0LG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19444_05 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA0LF_0LA0RE_1RF0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA0RF_0RA0LE_1LF0RB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19444_06 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA0LF_0LG0LF_0RA---_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA0RF_0RG0RF_0LA---_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19444_07 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA0LF_0LG0LF_0RA---_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA0RF_0RG0RF_0LA---_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19444_08 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA0LF_0LG0LF_0RA---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA0RF_0RG0RF_0LA---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19444_09 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA0LF_0LG0LF_0RG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA0RF_0RG0RF_0LG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19444_10 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA0LF_1LA0RF_0LA0LB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA0RF_1RA0LF_0RA0RB_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19444_11 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA0LF_1LA0RF_0LA0LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA0RF_1RA0LF_0RA0RB_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19444_12 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA0LF_1LA0RF_0LA0LB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA0RF_1RA0LF_0RA0RB_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19444_13 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA0LF_1LG0LF_0RA---_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA0RF_1RG0RF_0LA---_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19444_14 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA0LG_0LA0LF_0RA---_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA0RG_0RA0RF_0LA---_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
