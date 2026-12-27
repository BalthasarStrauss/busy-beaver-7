(* IND7_030.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 30) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_030_00 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RF0LD_1LE1LC_0RD---_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_01 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RF0LD_1LE1LC_1LF---_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_02 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RF0LD_1LE1LC_1RF---_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_03 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RC_1LA1RF_0RB1LB_1RD0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_04 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RC_1LA1RF_0RE1LB_1RD0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_05 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RF_1LA1RC_0RB1LB_0RG1RA_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_06 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RF_1LA1RC_0RB1LB_0RG1RA_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_07 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RF_1LA1RC_0RB1LB_1RG1RA_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_08 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RF_1LA1RC_0RE1LB_1RG1RA_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_09 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RF_1LA1RF_0RB1LB_1RD0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_10 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RF_1LA1RF_0RE1LB_1RD0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_11 : ~halts (TM_from_str "1RB1LA_1RC0LF_0LD0RE_1LA1RE_1RD0RG_0RB1LB_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_12 : ~halts (TM_from_str "1RB1LA_1RC0LF_0LD0RE_1LA1RE_1RD0RG_0RF1LB_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_13 : ~halts (TM_from_str "1RB1LA_1RC0LF_0RD0RE_1LD1LE_0RG1RA_0RB1LB_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_14 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD0RC_1LE1RG_---1RA_0RB1LB_1RD0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_15 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD0RC_1LE1RG_---1RA_0RF1LB_1RD0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_16 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD0RE_1LE1RC_0RG1RA_0RB1LB_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_17 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD0RE_1LE1RC_0RG1RA_0RB1LB_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_18 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD0RE_1LE1RC_1RG1RA_0RB1LB_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_19 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD0RE_1LE1RC_1RG1RA_0RF1LB_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_20 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD0RG_1LE1RG_---1RA_0RB1LB_1RD0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_21 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD0RG_1LE1RG_---1RA_0RF1LB_1RD0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_22 : ~halts (TM_from_str "1RB1LA_1RC0LG_0LD0RE_1LF1RE_1RD0RF_---1RA_0RB1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_23 : ~halts (TM_from_str "1RB1LA_1RC0LG_0LD0RE_1LF1RE_1RD0RF_---1RA_0RG1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_030_24 : ~halts (TM_from_str "1RB1LA_1RC0RA_0RD---_1LE0LB_0LF1LD_0LG1LF_0RA0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.
