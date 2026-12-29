(* SBC7_1704.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1704) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1704_00 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LF_---0RB_0LA0RD_1RG0RF_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1704_01 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LF_0LA0RB_0LA---_1RG0RF_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1704_02 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LF_0LA0RB_0LA---_1RG0RF_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1704_03 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LF_0LA0RB_0LA---_1RG0RF_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1704_04 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD1LE_0LA0RB_0LA0RF_---1RG_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1704_05 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LF_1LA0LF_0LC1LF_0LB0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RF_1RA0RF_0RC1RF_0RB0LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1704_06 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LF_1LA1LF_0LB1RA_---0RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1704_07 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA0LF_0LB1RA_0RC0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1704_08 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA0LG_0LC0LF_0RB---_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA0RG_0RC0RF_0LB---_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1704_09 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA0LG_0LC0LF_0RE---_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA0RG_0RC0RF_0LE---_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1704_10 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA0LG_0LC0LF_1RD---_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA0RG_0RC0RF_1LD---_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1704_11 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA0LG_0LC1LF_0LA---_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA0RG_0RC1RF_0RA---_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1704_12 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA0LG_0LC1LF_0LA---_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA0RG_0RC1RF_0RA---_1LF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1704_13 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA0LG_0LC1LF_0LB---_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA0RG_0RC1RF_0RB---_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1704_14 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA0LG_0LC1LF_0RG---_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA0RG_0RC1RF_0LG---_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
