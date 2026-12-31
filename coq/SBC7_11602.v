(* SBC7_11602.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11602) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11602_00 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA---_0LF1LB_0RD1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA---_0RF1RB_0LD1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11602_01 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA---_0LF1LB_0RD1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA---_0RF1RB_0LD1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11602_02 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA---_0LF1LB_0RD1LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA---_0RF1RB_0LD1RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11602_03 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA---_0LF1LB_1RB1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA---_0RF1RB_1LB1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11602_04 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA---_0LF1LB_1RB1LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA---_0RF1RB_1LB1RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11602_05 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA---_0LF1RB_0RD1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA---_0RF1LB_0LD1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11602_06 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA---_0LF1RB_0RD1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA---_0RF1LB_0LD1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11602_07 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA---_0LF1RB_0RD1LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA---_0RF1LB_0LD1RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11602_08 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA---_0LF1RB_1RB1LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA---_0RF1LB_1LB1RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11602_09 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA---_0LF1RB_1RB1LG_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA---_0RF1LB_1LB1RG_0RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11602_10 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA---_0LF1RB_1RB1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA---_0RF1LB_1LB1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11602_11 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA---_0LF1RB_1RB1LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA---_0RF1LB_1LB1RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11602_12 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA1RG_0LF0RD_0RD1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA1LG_0RF0LD_0LD1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11602_13 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA1RG_0LF0RD_1RB1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA1LG_0RF0LD_1LB1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11602_14 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA1RG_0LF0RE_0RD1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA1LG_0RF0LE_0LD1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
