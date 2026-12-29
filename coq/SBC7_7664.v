(* SBC7_7664.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7664) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7664_00 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_0RE0LG_1LD1LF_0LA0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_0LE0RG_1RD1RF_0RA0LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7664_01 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_0RE0LG_1LF---_0LA0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_0LE0RG_1RF---_0RA0LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7664_02 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_0RE0LG_1LF1LC_0LA0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_0LE0RG_1RF1RC_0RA0LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7664_03 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_0RE0LG_1LF1LC_0LA0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_0LE0RG_1RF1RC_0RA0LF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7664_04 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_0RE0LG_1LF1LG_0RE0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_0LE0RG_1RF1RG_0LE0LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7664_05 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_0RE0LG_1LF1RB_0LA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_0LE0RG_1RF1LB_0RA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7664_06 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_0RE0LG_1LF1RF_0LA0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_0LE0RG_1RF1LF_0RA0LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7664_07 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_0RE1LD_1LF0LF_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_0LE1RD_1RF0RF_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7664_08 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_1RE0LF_1LE0LA_0LA0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_1LE0RF_1RE0RA_0RA0LG_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7664_09 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_1RE0LF_1LE0LA_0LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_1LE0RF_1RE0RA_0RA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7664_10 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_1RE0LF_1LE0RB_0LA0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_1LE0RF_1RE0LB_0RA0LG_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7664_11 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_1RE0LF_1LE0RB_0LA0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_1LE0RF_1RE0LB_0RA0LG_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7664_12 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_1RE0LF_1LE0RB_0LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_1LE0RF_1RE0LB_0RA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7664_13 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_1RE0LG_0LE0RF_1LG0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_1LE0RG_0RE0LF_1RG0LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7664_14 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_1RE0LG_1LE0LA_---0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_1LE0RG_1RE0RA_---0LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
