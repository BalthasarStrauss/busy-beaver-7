(* SBC7_9400.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9400) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9400_00 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RG_1LA0LA_0LF0LD_1RC1RC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LG_1RA0RA_0RF0RD_1LC1LC_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9400_01 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RG_1LA0LA_0LF0LD_1RE1RC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LG_1RA0RA_0RF0RD_1LE1LC_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9400_02 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RG_1LA0LA_1LF0LD_0LA0RC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LG_1RA0RA_1RF0RD_0RA0LC_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9400_03 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1LC_1LA0RF_0LD0LG_0LA0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1RC_1RA0LF_0RD0RG_0RA0LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9400_04 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1LC_1LA0RF_0LD0LG_0LD0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1RC_1RA0LF_0RD0RG_0RD0LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9400_05 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1LC_1LA0RF_0LD0LG_0RA0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1RC_1RA0LF_0RD0RG_0LA0LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9400_06 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1LE_1LA---_0LF0LG_1LA0RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1RE_1RA---_0RF0RG_1RA0LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9400_07 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1LE_1LA---_0LF0LG_1LA0RA_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1RE_1RA---_0RF0RG_1RA0LA_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9400_08 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1LE_1LA---_0LF0LG_1LA0RA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1RE_1RA---_0RF0RG_1RA0LA_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9400_09 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1LE_1LA---_0LF0LG_1LD0RA_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1RE_1RA---_0RF0RG_1RD0LA_1RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9400_10 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1LE_1LA0LA_0LF0LD_0LG0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1RE_1RA0RA_0RF0RD_0RG0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9400_11 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1LE_1LA0LA_0LF0LD_0LG0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1RE_1RA0RA_0RF0RD_0RG0LA_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9400_12 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1LE_1LA0LA_0LF0LD_0LG0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1RE_1RA0RA_0RF0RD_0RG0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9400_13 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1LE_1LA0LA_0LF0LD_1LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1RE_1RA0RA_0RF0RD_1RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9400_14 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1LE_1LA0LA_0LF0LD_1LG0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1RE_1RA0RA_0RF0RD_1RG0LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
