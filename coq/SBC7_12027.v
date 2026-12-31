(* SBC7_12027.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12027) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_12027_00 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1LG_0LG0RA_0LB---_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1RG_0RG0LA_0RB---_1RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12027_01 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1LG_0LG0RA_0LB---_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1RG_0RG0LA_0RB---_1RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12027_02 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RF_---0RA_1RG0LB_0LG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1LF_---0LA_1LG0RB_0RG1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12027_03 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RF_0LE1LF_0LB1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1LF_0RE1RF_0RB1LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12027_04 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RF_0LF0RA_0LB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1LF_0RF0LA_0RB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12027_05 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RF_0LG0RA_0LB---_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1LF_0RG0LA_0RB---_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12027_06 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RF_0LG0RA_0LB---_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1LF_0RG0LA_0RB---_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_12027_07 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RF_0LG0RA_0LB---_0RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1LF_0RG0LA_0RB---_0LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_12027_08 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RF_0LG0RA_0LB---_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1LF_0RG0LA_0RB---_1RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12027_09 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RF_0LG0RA_0LB---_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1LF_0RG0LA_0RB---_1RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12027_10 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RF_1LF0RA_0LB0RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1LF_1RF0LA_0RB0LG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12027_11 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RG_0LF0RA_0LB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1LG_0RF0LA_0RB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12027_12 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RG_0LF0RA_0LD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1LG_0RF0LA_0RD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12027_13 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RG_0LG0RA_0LB---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1LG_0RG0LA_0RB---_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_12027_14 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RG_0LG0RA_0LB---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1LG_0RG0LA_0RB---_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
