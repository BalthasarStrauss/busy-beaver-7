(* SBC7_9985.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9985) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9985_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE1RC_1RC0LG_0LB---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE1LC_1LC0RG_0RB---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9985_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1RE---_0LA0RC_0LB0LG_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1LE---_0RA0LC_0RB0RG_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9985_02 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF1LD_1RE---_0RC0LA_0LB0LG_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF1RD_1LE---_0LC0RA_0RB0RG_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9985_03 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RG0LD_1LE1RC_1RB0RA_0LE0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LG0RD_1RE1LC_1LB0LA_0RE0RC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_9985_04 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RG1LD_0LE0LE_0RF1LF_0LG---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LG1RD_0RE0RE_0LF1RF_0RG---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_9985_05 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RG1LD_0LE0LG_0RF1LF_0LG---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LG1RD_0RE0RG_0LF1RF_0RG---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_9985_06 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RG1LD_0LE0RA_0RF1LF_0LG---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LG1RD_0RE0LA_0LF1RF_0RG---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_9985_07 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RG1LD_0LE0RC_0RF1LF_0LG---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LG1RD_0RE0LC_0LF1RF_0RG---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_9985_08 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RG1LD_0LE0RE_0RF1LF_0LG---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LG1RD_0RE0LE_0LF1RF_0RG---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_9985_09 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RG1LD_0LE1RB_0RE1LF_0LG---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LG1RD_0RE1LB_0LE1RF_0RG---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_9985_10 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RG1LD_0LE1RB_0RF1LF_0LG---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LG1RD_0RE1LB_0LF1RF_0RG---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9985_11 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RE0LD_1LA---_1LD1RB_0RG0LC_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LE0RD_1RA---_1RD1LB_0LG0RC_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9985_12 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RE0LD_1LA---_1LD1RB_0RG0LF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LE0RD_1RA---_1RD1LB_0LG0RF_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9985_13 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RE0LD_1LA---_1LD1RB_0RG0RE_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LE0RD_1RA---_1RD1LB_0LG0LE_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9985_14 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RE0LD_1LA---_1LD1RB_0RG1LD_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LE0RD_1RA---_1RD1LB_0LG1RD_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
