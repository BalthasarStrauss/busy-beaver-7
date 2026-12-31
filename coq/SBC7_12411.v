(* SBC7_12411.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12411) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_12411_00 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RF0LD_0LE---_1LF1LF_1LB0RA_0RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LF0RD_0RE---_1RF1RF_1RB0LA_0LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_12411_01 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RF0LD_0LE---_1LF1LF_1LB0RA_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LF0RD_0RE---_1RF1RF_1RB0LA_0LC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;1;0] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_12411_02 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RF0LD_0LE---_1LF1LF_1LB0RA_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LF0RD_0RE---_1RF1RF_1RB0LA_0LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_12411_03 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RF0LD_0LE---_1RD1LF_1LB0RA_0RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LF0RD_0RE---_1LD1RF_1RB0LA_0LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_12411_04 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RF0LD_0LE---_1RD1LF_1LB0RA_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LF0RD_0RE---_1LD1RF_1RB0LA_0LC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_12411_05 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RF0LD_0LE---_1RD1LF_1LB0RA_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LF0RD_0RE---_1LD1RF_1RB0LA_0LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_12411_06 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RF0LD_1LE1LB_0RD0LB_---0RA_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LF0RD_1RE1RB_0LD0RB_---0LA_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_12411_07 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RF0LD_1LE1LB_1LC0LB_---0RA_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LF0RD_1RE1RB_1RC0RB_---0LA_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=1 *)
Lemma sbc7_12411_08 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RF0LD_1LE1LB_1LC0LE_---0RA_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LF0RD_1RE1RB_1RC0RE_---0LA_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12411_09 : ~halts (TM_from_str "1RB1RG_1LC1LE_---1RD_0LE0LB_1RF0LD_1RA1LF_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_12411_10 : ~halts (TM_from_str "1RB1RG_1LC1LE_0LD1LB_0RA---_0LF0LF_1RD0LC_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0RD1RB_0LA---_0RF0RF_1LD0RC_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12411_11 : ~halts (TM_from_str "1RB1RG_1LC1LE_0LD1RD_0RA1LB_0LD0LF_1RD---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0RD1LD_0LA1RB_0RD0RF_1LD---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12411_12 : ~halts (TM_from_str "1RB1RG_1LC1LE_0LD1RD_0RA1LB_0LD0LF_1RD---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0RD1LD_0LA1RB_0RD0RF_1LD---_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12411_13 : ~halts (TM_from_str "1RB1RG_1LC1LE_0LD1RD_0RA1LB_0LD1LF_1RG---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0RD1LD_0LA1RB_0RD1RF_1LG---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12411_14 : ~halts (TM_from_str "1RB1RG_1LC1LE_0LD1RD_0RA1LB_0LD1LF_1RG---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0RD1LD_0LA1RB_0RD1RF_1LG---_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
