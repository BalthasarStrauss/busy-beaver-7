(* IND7_011.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 11) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_011_00 : ~halts (TM_from_str "1RB0LG_0RC1LB_0RD0LB_1RE1RD_1RF1LE_1LA0RD_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_01 : ~halts (TM_from_str "1RB0LG_0RC1LB_0RD0RD_1RE1RD_1RF1LE_1LA0RD_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_02 : ~halts (TM_from_str "1RB0LG_0RC1LB_0RD0RE_1LA0RF_1RD1LE_1RE1RF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_03 : ~halts (TM_from_str "1RB0LG_0RC1LB_0RD1RD_1LA0RE_1RF1RE_1RD1LF_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_04 : ~halts (TM_from_str "1RB0LG_0RC1LB_0RD1RD_1LA0RE_1RF1RE_1RD1LF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_05 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LA0RD_1RE1LD_1LG0RF_1RD1RF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_06 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LB0RD_1RE1RD_1RF1LE_1LA0RD_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_07 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD0RD_1RE1RD_1RF1LE_1LA0RD_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_08 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD0RE_0LE0LG_1RF1RE_1RC1LF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_09 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD0RE_0LE1RG_1RF1RE_1RC1LF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_10 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD0RE_0RB0LG_1RF1RE_1RC1LF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_11 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD0RE_0RB1RG_1RF1RE_1RC1LF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_12 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD0RE_0RC0LG_1RF1RE_1RC1LF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_13 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD0RE_0RC1RG_1RF1RE_1RC1LF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_14 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD0RF_1LE0LG_1RC1LE_1RE1RF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_15 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD0RF_1LE1RG_1RC1LE_1RE1RF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_16 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD0RF_1RE0LG_1RC1LE_1RE1RF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_17 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD0RF_1RE1RG_1RC1LE_1RE1RF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_18 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LD0LA_0LE0RF_1LA1LE_1RB1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_19 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LD0LF_0LE0RF_1LA1LE_1RB1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_20 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LD1RE_0LD1LB_0RF---_1RF1RA_0RE0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_21 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RG_0LE---_0RA0LF_1LB1LF_1RE1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_22 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RE_1RC1LD_1RC1RF_---1RA_0RB1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_23 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RE_1RC1LD_1RC1RF_---1RA_0RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_011_24 : ~halts (TM_from_str "1RB0LG_1LB0LC_0RD1RB_1RE1LD_1LA0RF_1RD1RF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
