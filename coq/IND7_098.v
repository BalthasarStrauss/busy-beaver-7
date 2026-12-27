(* IND7_098.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 98) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_098_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RC_1LA0LE_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RC_1LD0LE_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RC_1RE0LF_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD---_0LA1RD_1LF1LE_1LA1RF_1RD1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RG_0LA1RD_1LF1LE_1LA1RF_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_0LA1RD_1LF1LE_1LA1RF_0LB1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_0LA1RD_1LF1LE_1LA1RF_0LG1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_0LA1RD_1LF1LE_1LA1RF_1RD1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_08 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD0RG_0LA0LG_1LF1LE_1LA1RF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_09 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD0RG_0LA1RD_1LF1LE_1LA1RF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_10 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD0RG_0LA0LG_1LF1LE_1LA1RF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_11 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD0RG_0LA1RD_1LF1LE_1LA1RF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_12 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD1RG_0LA1RD_1LF1LE_1LA1RF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_13 : ~halts (TM_from_str "1RB0LE_0RC1LF_0LD0LA_1LA1RD_1LD1LE_---1RG_0RC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_14 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RG_0LA1RD_1LF1LE_1LA1RF_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_15 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LC1RD_1LA0LG_1LF1LD_0LD1LE_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_16 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD1RD_1LA0LG_1LF1LD_0LB1LE_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_17 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD1RD_1LA0LG_1LF1LD_0LD1LE_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_18 : ~halts (TM_from_str "1RB0LE_0RC1RC_0LD0LG_1LA---_1LF1LE_1LA1RF_1RB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_19 : ~halts (TM_from_str "1RB0LE_0RC1RC_0LD0LG_1LA---_1LF1LE_1LA1RF_1RB0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_20 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0LA_1LA1RD_1LD1LE_---0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_21 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0LA_1LA1RD_1LD1LE_---0LG_1RB0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_22 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0LG_1LA1RD_1LD1LE_---0LG_1RB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_23 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0LG_1LA1RD_1LD1LE_---0LG_1RB0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_098_24 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD0LA_0LD0RE_1LF1LE_1LA1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.
