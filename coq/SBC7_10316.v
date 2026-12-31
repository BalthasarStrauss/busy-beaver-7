(* SBC7_10316.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10316) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10316_00 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RB_0RE0LF_1LF1RD_0LA---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LB_0LE0RF_1RF1LD_0RA---_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10316_01 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RB_0RE0LF_1LF1RD_0LA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LB_0LE0RF_1RF1LD_0RA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10316_02 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RB_0RE0LF_1LF1RD_0LA---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LB_0LE0RF_1RF1LD_0RA---_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10316_03 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RB_0RE0LF_1LF1RD_0LA---_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LB_0LE0RF_1RF1LD_0RA---_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10316_04 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RB_0RE0LF_1LF1RD_0LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LB_0LE0RF_1RF1LD_0RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10316_05 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RB_0RE0LF_1LF1RD_0LA---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LB_0LE0RF_1RF1LD_0RA---_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10316_06 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD1LF_1LE0LE_---1LF_0LA0LD_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD1RF_1RE0RE_---1RF_0RA0RD_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10316_07 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD1RB_1RE0LF_0LB1RC_---0LA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD1LB_1LE0RF_0RB1LC_---0RA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10316_08 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD1RB_1RE0LF_0LC1RC_---0LA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD1LB_1LE0RF_0RC1LC_---0RA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10316_09 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD1RB_1RE0LF_0RB1RC_---0LA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD1LB_1LE0RF_0LB1LC_---0RA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10316_10 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD1RB_1RE0LF_0RC1RC_---0LA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD1LB_1LE0RF_0LC1LC_---0RA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10316_11 : ~halts (TM_from_str "1RB1LG_0RC1RB_1RD---_0RE1LG_1LF0LB_0LA0LF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_1LD---_0LE1RG_1RF0RB_0RA0RF_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10316_12 : ~halts (TM_from_str "1RB1LG_0RC1RB_1RD---_0RE1LG_1LF1RD_0LA0LF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_1LD---_0LE1RG_1RF1LD_0RA0RF_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10316_13 : ~halts (TM_from_str "1RB1LG_0RC1RB_1RD---_0RE1RF_1LF0LB_0LA0LF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_1LD---_0LE1LF_1RF0RB_0RA0RF_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_10316_14 : ~halts (TM_from_str "1RB1LG_0RC1RB_1RD---_1LE1RE_0LA0RF_1LG0LF_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_1LD---_1RE1LE_0RA0LF_1RG0RF_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
