(* SBC7_11642.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11642) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11642_00 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA0RG_0LE1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA0LG_0RE1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11642_01 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LE1LF_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RE1RF_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11642_02 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LE1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RE1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11642_03 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LE1LF_1LD0LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RE1RF_1RD0RB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11642_04 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LE1LF_1LD1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RE1RF_1RD1RB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11642_05 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LF---_1LB1LC_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RF---_1RB1RC_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11642_06 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LF---_1LB1LC_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RF---_1RB1RC_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11642_07 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LF---_1LC1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RF---_1RC1RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11642_08 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LF---_1RD1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RF---_1LD1RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11642_09 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LF---_1RG1LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RF---_1LG1RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11642_10 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LF---_1RG1LC_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RF---_1LG1RC_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11642_11 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LF---_1RG1LC_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RF---_1LG1RC_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11642_12 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LF0LB_1LE1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RF0RB_1RE1RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11642_13 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LF1LB_1LE1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RF1RB_1RE1RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11642_14 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RE_0LA1RB_0LF1LB_1RB1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LE_0RA1LB_0RF1RB_1LB1RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
