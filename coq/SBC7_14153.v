(* SBC7_14153.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14153) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14153_00 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD0LE_0RF---_1LG0LE_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD0RE_0LF---_1RG0RE_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14153_01 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD0LE_0RF---_1LG0LE_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD0RE_0LF---_1RG0RE_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14153_02 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD0LE_0RF---_1LG0RB_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD0RE_0LF---_1RG0LB_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [0;1] [0] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14153_03 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD0LE_0RF---_1LG1LB_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD0RE_0LF---_1RG1RB_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [0;1] [0] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14153_04 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD0LE_0RF---_1LG1LB_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD0RE_0LF---_1RG1RB_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [0;1] [0] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14153_05 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD0LE_0RF---_1LG1LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD0RE_0LF---_1RG1RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [0;1] [0] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14153_06 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD0LE_0RF---_1LG1LC_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD0RE_0LF---_1RG1RC_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14153_07 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD0LE_0RF---_1LG1LC_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD0RE_0LF---_1RG1RC_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14153_08 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD0LE_0RF0LE_1LE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD0RE_0LF0RE_1RE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [0;1] [0] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14153_09 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD0LE_0RF1RD_1LE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD0RE_0LF1LD_1RE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [0;1] [0] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14153_10 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD1LE_0LA---_1LG0LG_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD1RE_0RA---_1RG0RG_0LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14153_11 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD1LE_0LA---_1LG0RA_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD1RE_0RA---_1RG0LA_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14153_12 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD1LE_0LA---_1LG0RA_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD1RE_0RA---_1RG0LA_0LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14153_13 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD1LE_0LA---_1LG0RG_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD1RE_0RA---_1RG0LG_0LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14153_14 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD1LE_0LA---_1LG1LB_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD1RE_0RA---_1RG1RB_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.
