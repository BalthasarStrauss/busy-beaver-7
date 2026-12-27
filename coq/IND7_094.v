(* IND7_094.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 94) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_094_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD1LG_1LE1LD_1LA1RE_---1RB_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD1RG_1LE1LD_1LA1RE_---1RB_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD---_1LE1LD_1LA1RE_0RG1RB_0LD0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA---_1LE1LD_1LA1RE_1RG1RB_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LA0LG_---1LE_1LF1LE_1LA1RF_0RE1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LA0LG_1LE1RD_1RB0LF_1LD1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LA1RC_---1LE_1LF1LE_1LA1RF_0RE1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LA1RC_1LE1RD_1RB0LF_1LD1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_08 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD1RG_0LE1LA_0LF---_1LG1LF_1RC1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RF_1LE1LD_0LA1RE_---0RC_1LA1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_10 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RF_---1LE_1LB1LG_0RG1RF_0LB1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_11 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RF_---1LE_1RB1LG_0RG1RF_0LB1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_12 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RG_---0LE_1LF1LD_1LA1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_13 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RG_---0LE_1LF1LD_1LG1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_14 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RG_---1LE_0RF1LF_0LB1LA_0RF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_15 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_1LA1LD_---0RF_1RG1RF_0LD0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_16 : ~halts (TM_from_str "1RB0LD_1RC1LC_0LA0LF_1LE1LD_1LA1RE_0RG0RC_1RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_17 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1RC_1LC1LD_1RG1RF_---0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_18 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LA0LB_1LE1LD_1LA1RE_0LA1RG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_19 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LA0LG_1LE1LD_1LA1RE_0LA1RG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_20 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LA1RC_1LE1LD_1LA1RE_0LA1RG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_21 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LA1RC_1LE1LD_1LA1RE_1LB1RG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_22 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LA1LG_1LA1LE_0LF0RA_0LD---_1RE0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_23 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LA1LG_1LA1LE_0LF0RA_1LC---_1RE0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_094_24 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LA1LG_1LA1LE_0LF0RA_1RC---_1RE0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.
