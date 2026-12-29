(* SBC7_7434.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7434) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7434_00 : ~halts (TM_from_str "1RB1LC_0LC0LF_0RD1RD_0RE1LG_1LF1RD_0LA---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_0LD1LD_0LE1RG_1RF1LD_0RA---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7434_01 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC0LB_0LA0LG_0RG0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC0RB_0RA0RG_0LG0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7434_02 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC1LB_0LA0LG_0RD0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC1RB_0RA0RG_0LD0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7434_03 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC1LB_0LA0RF_0RD0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC1RB_0RA0LF_0LD0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7434_04 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC1LB_0LA0RG_0RD---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC1RB_0RA0LG_0LD---_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7434_05 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC1LB_0LA0RG_0RD0LE_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC1RB_0RA0LG_0LD0RE_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7434_06 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC1LB_0LA1RC_0RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC1RB_0RA1LC_0LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7434_07 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC1LB_0LA1RF_0RD0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC1RB_0RA1LF_0LD0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7434_08 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC1LB_0LA1RG_0RD---_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC1RB_0RA1LG_0LD---_0RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7434_09 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC1LB_0LA1RG_0RD0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC1RB_0RA1LG_0LD0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7434_10 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC1LB_0LA1RG_0RD0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC1RB_0RA1LG_0LD0RE_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7434_11 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC1LB_0LA1RG_0RD0LE_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC1RB_0RA1LG_0LD0RE_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7434_12 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC1LF_0RD1RG_0LA0LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC1RF_0LD1LG_0RA0RE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7434_13 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LF0RD_1LE0RD_1RE0RC_0LA1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RF0LD_1RE0LD_1LE0LC_0RA1LG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7434_14 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LF0RD_1LE0RF_1RE0RC_0LA1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RF0LD_1RE0LF_1LE0LC_0RA1LG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
