(* SBC7_9405.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9405) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9405_00 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA0RG_0LF0RC_1LC0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA0LG_0RF0LC_1RC0RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9405_01 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA0RG_0LF0RC_1LC0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA0LG_0RF0LC_1RC0RD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9405_02 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA0RG_1RA0LF_1LC0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA0LG_1LA0RF_1RC0RD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9405_03 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA1RF_0LF0LG_1LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA1LF_0RF0RG_1RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9405_04 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_1LA---_0LA0LF_0RB0LG_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_1RA---_0RA0RF_0LB0RG_1RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9405_05 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_1LA---_0LA0LF_0RB0LG_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_1RA---_0RA0RF_0LB0RG_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9405_06 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_1LA---_0LA0LF_1LG0LA_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_1RA---_0RA0RF_1RG0RA_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9405_07 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_1LA---_0LA0LF_1LG0LA_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_1RA---_0RA0RF_1RG0RA_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9405_08 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_1RA---_0LF0LA_1LC0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_1LA---_0RF0RA_1RC0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9405_09 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RD_1LA0LG_1LF0LF_1RG0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LD_1RA0RG_1RF0RF_1LG0RA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9405_10 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RF_0LA---_0LA0RG_0RE1LB_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_9405_11 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RF_0LA1LG_0LC0RA_0LE1RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LF_0RA1RG_0RC0LA_0RE1LC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;1;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_9405_12 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RF_0LA1LG_0LC0RA_0LE1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LF_0RA1RG_0RC0LA_0RE1LE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;1;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_9405_13 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RF_0LA1LG_0LC0RA_0LE1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LF_0RA1RG_0RC0LA_0RE1LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;1;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9405_14 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RF_0RA---_0LA0RG_0RE1LB_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
