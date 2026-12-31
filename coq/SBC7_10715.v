(* SBC7_10715.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10715) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_10715_00 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LC1LD_1LE0LE_1LF0RF_1RG0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RC1RD_1RE0RE_1RF0LF_1LG0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_10715_01 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LC1LD_1LE0LE_1LF0RF_1RG0LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RC1RD_1RE0RE_1RF0LF_1LG0RD_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10715_02 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RA_---0LE_1LB0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0LA_---0RE_1RB0RF_1RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10715_03 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RA_---0LE_1LB0LF_1LE1LG_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0LA_---0RE_1RB0RF_1RE1RG_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10715_04 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RA_0LD0LE_1LB0LF_1LE0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0LA_0RD0RE_1RB0RF_1RE0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10715_05 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RA_0LG0LE_1LB0LF_1LE1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0LA_0RG0RE_1RB0RF_1RE1RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10715_06 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RA_1LG0LE_1LB0LF_1LE0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0LA_1RG0RE_1RB0RF_1RE0LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10715_07 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RA_1LG1LE_0LF1RF_---0LG_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0LA_1RG1RE_0RF1LF_---0RG_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10715_08 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RA_1RB0LE_0LC0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0LA_1LB0RE_0RC0RF_1RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10715_09 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RA_1RB0LE_1LC0LF_1LE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0LA_1LB0RE_1RC0RF_1RE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10715_10 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RA_1RB0LE_1LC0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0LA_1LB0RE_1RC0RF_1RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10715_11 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RA_1RC0LE_0LC0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0LA_1LC0RE_0RC0RF_1RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10715_12 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RA_1RC0LE_1LC0LF_1LE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0LA_1LC0RE_1RC0RF_1RE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10715_13 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RA_1RC0LE_1LC0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0LA_1LC0RE_1RC0RF_1RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10715_14 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LA_---0LE_1LB0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RA_---0RE_1RB0RF_1RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
