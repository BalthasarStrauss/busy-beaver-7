(* SBC7_9634.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9634) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9634_00 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RF_0LF1LA_0LC0LG_1RB---_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LF_0RF1RA_0RC0RG_1LB---_1RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9634_01 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RF_1RC0LA_1LC0LG_1LA0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LF_1LC0RA_1RC0RG_1RA0LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9634_02 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD1LE_---0LC_0LF0RB_1LA0LG_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD1RE_---0RC_0RF0LB_1RA0RG_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9634_03 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD1LF_---1LA_0LF0LG_0LB0RA_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD1RF_---1RA_0RF0RG_0RB0LA_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9634_04 : ~halts (TM_from_str "1RB1LE_1RC1RB_1RD0RF_1LA0LG_---0LF_0RB1LC_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9634_05 : ~halts (TM_from_str "1RB1LE_1RC1RB_1RD0RF_1LA0LG_---1RF_0RB0LF_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_9634_06 : ~halts (TM_from_str "1RB1LE_1RC1RB_1RD1LE_1LE1RG_1RE0LF_1RA0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9634_07 : ~halts (TM_from_str "1RB1LE_1RC1RC_0LD1RF_0RA0LA_0LA1LE_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9634_08 : ~halts (TM_from_str "1RB1LE_1RC1RC_0LD1RF_0RA0LE_0LA1LE_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9634_09 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD---_1LE1RE_0RG0LF_0LA1LE_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9634_10 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD---_1LE1RE_0RG0LF_0LA1RF_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9634_11 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD0RE_0RE0RG_1LF1RC_0LA0LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9634_12 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD0RE_1LB0RG_1LF1RC_0LA0LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9634_13 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD0RE_1LE0RG_1LF1RC_0LA0LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9634_14 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD0RE_1RE0RG_1LF1RC_0LA0LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.
