(* IND7_124.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 124) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_124_00 : ~halts (TM_from_str "1RB1LA_0RC0RG_0LD0LA_1LE1RD_0RA0LF_1LD1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_01 : ~halts (TM_from_str "1RB1LA_0RC0RG_0LD1LA_1LE0LF_1LG0RF_---1LD_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_02 : ~halts (TM_from_str "1RB1LA_0RC1LB_0RD0LF_1RE1RD_1RF---_0LA0RG_0LB0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_03 : ~halts (TM_from_str "1RB1LA_0RC1LB_0RD0LF_1RE1RD_1RF0LB_0LA1RG_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_04 : ~halts (TM_from_str "1RB1LA_0RC1LC_1LD0LC_0LA1RE_1RF0LE_0RG---_1RG1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_05 : ~halts (TM_from_str "1RB1LA_0RC1LD_0LD0RE_0LA1LD_0RF1RE_0LB1RG_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_06 : ~halts (TM_from_str "1RB1LA_0RC1LD_0LD0RE_0LA1LD_0RF1RE_0LB1RG_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_07 : ~halts (TM_from_str "1RB1LA_0RC1LD_0LD0RE_0LA1LD_0RF1RE_0LD1RG_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_08 : ~halts (TM_from_str "1RB1LA_0RC1LD_0LD0RE_0LA1LD_0RF1RE_0LD1RG_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_09 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0LC_0LA0LE_1RF0LB_0RG1RE_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_10 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RF_0LA0RE_0RG0LC_1RF1RD_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_11 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RF_1LE0RA_0LA0LD_1RG0RD_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_12 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0RG_0LE0LG_1LG0LF_1RE1RF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_13 : ~halts (TM_from_str "1RB1LA_0RC1LF_0LD0RD_0RE1RD_0LF1RG_0LA1LF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_14 : ~halts (TM_from_str "1RB1LA_0RC1LF_0LD0RD_0RE1RD_0LF1RG_0LA1LF_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_15 : ~halts (TM_from_str "1RB1LA_0RC1LF_0RD0LB_1RE1RD_0LA1RG_0LA1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_16 : ~halts (TM_from_str "1RB1LA_0RC1LF_0RD0LB_1RE1RD_0LA1RG_0LA1LF_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_17 : ~halts (TM_from_str "1RB1LA_0RC1LF_0RD0RD_1RE1RD_0LA1RG_0LA1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_18 : ~halts (TM_from_str "1RB1LA_0RC1LF_0RD0RD_1RE1RD_0LA1RG_0LA1LF_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_19 : ~halts (TM_from_str "1RB1LA_0RC1LF_1LB0RD_1RE1RD_0LA0RG_0LA1LF_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_20 : ~halts (TM_from_str "1RB1LA_0RC1LF_1LB0RD_1RE1RD_0LA1RG_0LA1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_21 : ~halts (TM_from_str "1RB1LA_0RC1LF_1LB0RD_1RE1RD_0LA1RG_0LA1LF_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_22 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LD0RE_0LA1LD_1RF1RE_0LA1RG_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_23 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LD0RE_0LA1LD_1RF1RE_0LB1RG_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_124_24 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LD0RE_0LA1LD_1RF1RE_0RC1RG_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.
