(* SBC7_12230.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12230) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12230_00 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RC_0LC0LB_0RA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LC_0RC0RB_0LA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12230_01 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RC_0LC0LB_0RA---_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LC_0RC0RB_0LA---_0RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12230_02 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RC_0LC0LB_0RA---_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LC_0RC0RB_0LA---_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12230_03 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RC_0LC0LB_0RA---_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LC_0RC0RB_0LA---_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12230_04 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RC_0LC0LB_0RA---_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LC_0RC0RB_0LA---_1LB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12230_05 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RC_0LC0LB_0RA---_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LC_0RC0RB_0LA---_1LE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12230_06 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RC_0RB0LB_0RA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LC_0LB0RB_0LA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12230_07 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RC_0RB0LB_0RA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LC_0LB0RB_0LA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12230_08 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RC_0RB0LB_0RA---_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LC_0LB0RB_0LA---_0RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12230_09 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RC_0RB0LB_0RA---_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LC_0LB0RB_0LA---_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12230_10 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RC_0RB0LB_0RA---_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LC_0LB0RB_0LA---_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12230_11 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RC_0RB0LB_0RA---_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LC_0LB0RB_0LA---_1LB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12230_12 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RC_1LC0LB_0RA0RD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LC_1RC0RB_0LA0LD_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12230_13 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RC_1LC0LB_0RA0RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LC_1RC0RB_0LA0LD_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12230_14 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RC_1LC0LB_0RA0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LC_1RC0RB_0LA0LG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
