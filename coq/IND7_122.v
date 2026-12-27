(* IND7_122.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 122) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_122_00 : ~halts (TM_from_str "1RB1LA_0LC0RD_1LD1LC_1RE1RD_0LF1LA_---0LG_1RB1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_01 : ~halts (TM_from_str "1RB1LA_0LC0RE_---0LD_1LA0LG_1RF1RE_1RA0RC_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_02 : ~halts (TM_from_str "1RB1LA_0LC0RE_---0LD_1LA1LF_0RF1RE_0LA1LG_1LA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_03 : ~halts (TM_from_str "1RB1LA_0LC0RE_---0LD_1LA1LF_0RF1RE_0LA1LG_1RA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_04 : ~halts (TM_from_str "1RB1LA_0LC0RE_---1LD_1RE0LG_1RF1RE_0LD1RA_1LA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_05 : ~halts (TM_from_str "1RB1LA_0LC0RE_---1LD_1RE1LG_1RF1RE_0LG1LA_0LA0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_06 : ~halts (TM_from_str "1RB1LA_0LC0RE_---1LD_1RE1LG_1RF1RE_0LG1RA_0LA0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_07 : ~halts (TM_from_str "1RB1LA_0LC0RE_0LE0LD_1LC1LD_1RF1RE_1RB1RG_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_08 : ~halts (TM_from_str "1RB1LA_0LC0RF_---0LD_0LE0LG_1LF1LE_1RA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_09 : ~halts (TM_from_str "1RB1LA_0LC0RF_---0LD_1LE1LC_1LF1LE_1RG1RF_0LC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_10 : ~halts (TM_from_str "1RB1LA_0LC0RF_---0LD_1LE1LD_1RA1RC_0RG1RF_0LE0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_11 : ~halts (TM_from_str "1RB1LA_0LC0RF_---0LD_1RE1LE_0LA1LG_0RE1RF_1LA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_12 : ~halts (TM_from_str "1RB1LA_0LC0RF_---0LD_1RE1LE_0LA1LG_0RE1RF_1RA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_13 : ~halts (TM_from_str "1RB1LA_0LC0RF_---1LD_1LE0LC_1LF0RC_1RG1RF_0LD1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_14 : ~halts (TM_from_str "1RB1LA_0LC0RF_---1LD_1LE0LC_1LF1LE_1RG1RF_0LD1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_15 : ~halts (TM_from_str "1RB1LA_0LC0RF_---1LD_1RE0LC_1LF1LE_1RG1RF_0LD1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_16 : ~halts (TM_from_str "1RB1LA_0LC0RF_0LD0RB_0LE0LG_1LF1LE_1RA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_17 : ~halts (TM_from_str "1RB1LA_0LC0RF_0RF0LD_0LE0LG_1LB1LE_1RA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_18 : ~halts (TM_from_str "1RB1LA_0LC0RF_0RF0LD_1RE0LG_1LB1LE_1RA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_19 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LA0LD_0LE0LG_1LC1LE_1RA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_20 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LA1LD_0LE0LD_0LB1LG_1RC1RF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_21 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LA1LD_0LE0LG_0LF1LE_1RC1RF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_22 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LA1LD_0LE0LG_1LC1LE_1RC1RF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_23 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LD0LD_0LE0LG_1LF0RC_1RA1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_122_24 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LD0LD_0LE0LG_1LF0RC_1RA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.
