(* SBC7_9078.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9078) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9078_00 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0LA---_0LB1LD_0LG0RA_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RG0LA_0LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9078_01 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0LA---_0LB1LD_0LG0RA_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RG0LA_0LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9078_02 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0LA---_0LB1LD_0LG0RA_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RG0LA_0LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9078_03 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0LA---_0LB1LD_0LG0RA_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RG0LA_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9078_04 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0LA---_0LB1LD_0LG0RA_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RG0LA_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9078_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0LA---_0LB1LD_0LG0RA_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RG0LA_1RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9078_06 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0LA---_0LB1LD_0LG0RA_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RG0LA_1RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9078_07 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0LA---_0LB1LD_0LG0RA_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RG0LA_1RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9078_08 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0LA---_0LB1LD_0LG0RA_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RG0LA_1RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9078_09 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0LA---_0LB1LD_0LG0RA_1LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RG0LA_1RG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9078_10 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0LA---_0LB1LD_0LG0RA_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RG0LA_1LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9078_11 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0LA---_0LB1LD_0LG0RA_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RG0LA_1LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9078_12 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0LA---_0LB1LD_0LG0RA_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RG0LA_1LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9078_13 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0LA---_0LB1LD_0LG0RG_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RG0LG_0LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9078_14 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0LA---_0LB1LD_0LG0RG_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RG0LG_0LD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
