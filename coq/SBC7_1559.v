(* SBC7_1559.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1559) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1559_00 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_1LB1RG_0LA0RD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1559_01 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_1LB1RG_0LA0RD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1559_02 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_1LB1RG_0LA0RD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1559_03 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_1LF0LA_1LC1RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1559_04 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_1LF0RF_0LA1RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1559_05 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_1LF1RB_0LA1RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1559_06 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RD_0RF1RG_0LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1559_07 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RF_0RD0LA_0RC0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1559_08 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RF_0RD0LA_0RC1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1559_09 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RF_0RD0LC_0RG---_0LD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1559_10 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RF_0RD0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1559_11 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RF_0RD0LG_0RG---_0LD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1559_12 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RF_0RD0RD_0RG---_0LD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1559_13 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RF_0RD0RD_0RG---_0LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1559_14 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RF_0RD0RF_0RG---_0LD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
