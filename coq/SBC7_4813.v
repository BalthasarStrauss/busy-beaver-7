(* SBC7_4813.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4813) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4813_00 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RD0LD_1LE0RA_1LC0LG_---1RD_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_1LD0RD_1RE0LA_1RC0RG_---1LD_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4813_01 : ~halts (TM_from_str "1RB0RA_1LC1LG_---1LD_1LE0RF_0LF0LB_1RA0LD_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_---1RD_1RE0LF_0RF0RB_1LA0RD_0LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4813_02 : ~halts (TM_from_str "1RB0RA_1LC1LG_---1LD_1LE0RF_0LF0LB_1RA0LD_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_---1RD_1RE0LF_0RF0RB_1LA0RD_1LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4813_03 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LE0LD_1LB0LC_1LF0RA_0RA---_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0RE0RD_1RB0RC_1RF0LA_0LA---_1LC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4813_04 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LE0LD_1LB0LC_1LF0RA_0RE---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0RE0RD_1RB0RC_1RF0LA_0LE---_1LC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4813_05 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LE0LD_1LB0LC_1LF0RA_0RE---_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0RE0RD_1RB0RC_1RF0LA_0LE---_1LC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4813_06 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LE0LD_1LB0LC_1LF0RC_0RA---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0RE0RD_1RB0RC_1RF0LC_0LA---_1LC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4813_07 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LE0LD_1LB0LC_1LF1LE_0RA---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0RE0RD_1RB0RC_1RF1RE_0LA---_1LC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4813_08 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LE0LD_1LB0LC_1LF1LF_0RA---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0RE0RD_1RB0RC_1RF1RF_0LA---_1LC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4813_09 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LE0LD_1LB0LC_1RC1LF_0RA---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0RE0RD_1RB0RC_1LC1RF_0LA---_1LC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_4813_10 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LF1LD_0RE1RF_1RA0LB_0RA0LG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4813_11 : ~halts (TM_from_str "1RB0RA_1LC1LG_0RB0LD_1LE---_1RF0LF_0LC0RA_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0LB0RD_1RE---_1LF0RF_0RC0LA_1RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4813_12 : ~halts (TM_from_str "1RB0RA_1LC1LG_0RG0LD_1LE---_1RF0LF_0LC0RA_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0LG0RD_1RE---_1LF0RF_0RC0LA_1RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4813_13 : ~halts (TM_from_str "1RB0RA_1LC1LG_0RG0LD_1LE---_1RF0LF_0LC0RA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0LG0RD_1RE---_1LF0RF_0RC0LA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4813_14 : ~halts (TM_from_str "1RB0RA_1LC1LG_1RB0LD_1LE---_1LF0LG_1LB1LB_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_1LB0RD_1RE---_1RF0RG_1RB1RB_0RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
