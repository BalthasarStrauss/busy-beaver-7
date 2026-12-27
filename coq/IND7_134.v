(* IND7_134.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 134) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_134_00 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RD1RC_0LE1LD_0LF0LA_1RG---_0RG0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_01 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RD1RC_0LE1LD_1LF0LA_1RB---_0RB1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_02 : ~halts (TM_from_str "1RB1LE_1LC1LB_1LD1RC_1RA0LB_1RG1RF_---0RE_0LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_03 : ~halts (TM_from_str "1RB1LE_1LC1RB_1RA0LD_1LB1LD_---1RF_0RG0RE_0LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_04 : ~halts (TM_from_str "1RB1LE_1LC1RC_1RD1RC_0LE1LD_0LF0LA_1RG---_0RG0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_05 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LD1RC_1RD1LA_0LF0LE_1RG1RC_0RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LD1RC_1RD1LA_0LF0LE_0LB0LG_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_07 : ~halts (TM_from_str "1RB1LE_1RC0RC_0LD1RC_1RD1LA_0LF0LE_1RG1RC_0RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_08 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LD0LF_1RE1RD_0LC1LA_1RA1LG_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_09 : ~halts (TM_from_str "1RB1LE_1RC0RE_0LD---_0LE1LD_1LF1RG_1RG0LF_0LA1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_10 : ~halts (TM_from_str "1RB1LE_1RC0RF_0LD---_0LE1LD_1LA0LA_0RB1RG_1RD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_11 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RC_0LE1LD_1LF0LA_1RB---_0RB0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_12 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RC_0LE1LD_1LF0LA_1RB---_0RB1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_13 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RD_1RE1RD_1RF0LG_0LE1LB_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_14 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RD_1RE1RD_1RF0LG_0LE1LB_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_15 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LD1LF_---0LA_0LF1LD_1RG1LF_0RC0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_16 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LD1LF_---0LA_0LF1LD_1RG1LF_0RF0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_17 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LD1LF_---0LA_0LF1LD_1RG1LF_1LB0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_18 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LD1LF_---0LA_0LF1LD_1RG1LF_1LD0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_19 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LD1LF_---0LA_0LF1LD_1RG1LF_1RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_20 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LD1LF_---0LA_0LF1LD_1RG1LF_1RB0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_21 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LD1LF_---0LA_0LF1LD_1RG1LF_1RG0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_22 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LD1RC_1RD1LA_0LF0LE_1RG1RC_0RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_23 : ~halts (TM_from_str "1RB1LF_0LC0LD_1RG1LD_0RE1RA_1RE1LA_0LB0LF_0RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_134_24 : ~halts (TM_from_str "1RB1LF_0LC0LE_0RG1LD_0LE1RD_1RE1LA_0LB0LF_1RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.
