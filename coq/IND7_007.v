(* IND7_007.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 7) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_007_00 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD0RF_0LE1RD_---1LA_1RG1RF_1RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_01 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD0RF_0LE1RE_---1LA_1RG1RF_1RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_02 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD0RF_1RE0LE_---1LA_1RG1RF_1RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_03 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD0RF_1RE1RE_---1LA_1RG1RF_1RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_04 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RC_0LA1RF_1LB1LE_0RC1RF_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_05 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RC_0LA1RF_1LB1LE_0RC1RF_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_06 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0LA_1LA1RD_0LF1RB_0LB1LF_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_07 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD1LD_1LE0LG_0LF0RB_1LG---_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_08 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1LF_0LA---_1LC1LE_0RG0RB_1LB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_09 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RC_0LA1RB_1LF1LE_0RC0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_10 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RC_0LA1RB_1LF1LE_0RC1LG_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_11 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RC_0LA1RB_1LF1LE_0RC1LG_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_12 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD0LA_1LA0RB_---1LF_1LG1LF_0LB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_13 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD0RG_1LA0LF_1LB1LE_0RD1RC_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_0RD0RG_1RE1RD_1LB1LE_1LA1RF_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_15 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD---_0RE1LF_1LD1RE_1LD1LG_1LA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_16 : ~halts (TM_from_str "1RB0LE_1LB1LC_0RD0RC_1RF1RE_0LG1RD_1LA0RB_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_17 : ~halts (TM_from_str "1RB0LE_1LB1LC_0RD1LE_1RA1RD_0LG0RF_1LA1RC_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_18 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0RD_---1LB_1LD0RF_1RG1RF_1RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_19 : ~halts (TM_from_str "1RB0LE_1LC0RE_---0LD_1RA0LF_1RA1RE_1LG1LF_0RE0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_20 : ~halts (TM_from_str "1RB0LE_1LC1LB_0RF1RD_1LA1RD_1RF1LB_0RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_21 : ~halts (TM_from_str "1RB0LE_1LC1LB_0RF1RD_1LE1RD_1RF0LB_0RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_22 : ~halts (TM_from_str "1RB0LE_1LC1LB_1LD1RC_0RE0LB_1RF0RF_0RA0RG_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_23 : ~halts (TM_from_str "1RB0LE_1LC1LB_1LD1RC_0RE0LB_1RF0RF_0RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_007_24 : ~halts (TM_from_str "1RB0LE_1LC1RB_0LA1LD_0RB1RD_1LF1LE_0RB1LG_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.
