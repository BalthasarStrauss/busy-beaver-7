(* SBC7_7569.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7569) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7569_00 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1RE_0LA1RB_0LD1LB_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1LE_0RA1LB_0RD1RB_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7569_01 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1RE_0LA1RB_0LD1LB_0RB0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1LE_0RA1LB_0RD1RB_0LB0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7569_02 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1RE_0LA1RB_0LD1LB_0RG0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1LE_0RA1LB_0RD1RB_0LG0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7569_03 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1RE_0LA1RB_0RC1LB_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1LE_0RA1LB_0LC1RB_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7569_04 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1RE_0LA1RB_0RC1LB_0RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1LE_0RA1LB_0LC1RB_0LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7569_05 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1RE_0LA1RC_0RC1LB_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1LE_0RA1LC_0LC1RB_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7569_06 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1RE_0LA1RC_0RC1LB_0RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1LE_0RA1LC_0LC1RB_0LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7569_07 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1RE_0LA1RF_0RC1LB_0RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1LE_0RA1LF_0LC1RB_0LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7569_08 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1RE_0LA1RF_0RC1LB_0RE0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1LE_0RA1LF_0LC1RB_0LE0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7569_09 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1RE_0LA1RG_0RC1LB_0RB---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1LE_0RA1LG_0LC1RB_0LB---_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7569_10 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1RE_0LA1RG_0RC1LB_0RB---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1LE_0RA1LG_0LC1RB_0LB---_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7569_11 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1RE_0LA1RG_0RC1LB_0RB0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1LE_0RA1LG_0LC1RB_0LB0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7569_12 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1RE_0LA1RG_0RC1LB_0RB0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1LE_0RA1LG_0LC1RB_0LB0RD_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7569_13 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1RE_0LA1RG_0RC1LB_0RB0LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1LE_0RA1LG_0LC1RB_0LB0RD_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7569_14 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1RE_0LA1RG_0RC1LB_0RE---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1LE_0RA1LG_0LC1RB_0LE---_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
