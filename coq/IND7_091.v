(* IND7_091.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 91) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_091_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LC_1LA1RD_---1RF_1LG0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LC_1LA1RD_---1RF_1RG0RE_0LA0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LC_1LA1RD_---1RF_1RG0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_03 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1LC_1LA1RD_---1RF_1LG0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_04 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1LC_1LA1RD_---1RF_1RG0RE_0LA0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_05 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1LC_1LA1RD_---1RF_1RG0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_06 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD0LC_1RE1LA_0RD0RF_0LB1LD_1RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_07 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RC_1LC1LD_---1RF_0RG0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_08 : ~halts (TM_from_str "1RB0LD_0LC0RF_0LA1RC_1LE1LD_1LA1RE_---1RG_1LC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_09 : ~halts (TM_from_str "1RB0LD_0LC0RF_0LA1RC_1LE1LD_1LA1RE_---1RG_1RC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_10 : ~halts (TM_from_str "1RB0LD_0LC1LE_1LA1RC_1LC1LD_---1RF_0RG0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_11 : ~halts (TM_from_str "1RB0LD_0LC1LE_1LA1RC_1LC1LD_0LE1RF_1RG0RE_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_12 : ~halts (TM_from_str "1RB0LD_0LC1LF_0LA1RC_1LE1LD_1LA1RE_---1RG_1LC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_13 : ~halts (TM_from_str "1RB0LD_0LC1LF_0LA1RC_1LE1LD_1LA1RE_---1RG_1RC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_14 : ~halts (TM_from_str "1RB0LD_0LC1RB_1RF1LA_0LE0LD_0LC1RG_0RC---_1RG1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_15 : ~halts (TM_from_str "1RB0LD_0RC---_0RD0RE_1LE1LG_1RF1RE_0LA1LF_0LC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_16 : ~halts (TM_from_str "1RB0LD_0RC---_0RD0RE_1LE1LG_1RF1RE_0LA1LF_0LD1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_17 : ~halts (TM_from_str "1RB0LD_0RC---_0RD0RE_1LE1LG_1RF1RE_0LA1LF_1LE1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_18 : ~halts (TM_from_str "1RB0LD_0RC---_0RD0RE_1LE1LG_1RF1RE_0LA1LF_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_19 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0RA_0LE1RD_0RA0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_20 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD0RG_1LE1LD_1LF0RD_0LA1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_21 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD0RG_1LE1LD_1LF1LE_0LA1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_22 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD---_1LE1LD_1LA1RE_0RG1RB_0LC0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_23 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD---_1LE1LD_1LA1RE_1RG1RB_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_091_24 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD1RG_1LE1LD_1LA1RE_---1RB_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
