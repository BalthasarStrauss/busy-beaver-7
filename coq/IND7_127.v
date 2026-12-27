(* IND7_127.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 127) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_127_00 : ~halts (TM_from_str "1RB1LA_1LC0RE_---1LD_1RE0LG_1RF1RE_0LD1RA_1LA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_01 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LC1LD_1LA0LF_0RC1RE_1LG0RB_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_02 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LC1LD_1RA0LF_0RC1RE_1LG0RB_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_03 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LF1RD_---0LA_1RC1RE_1LG1LF_1LA0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE0LC_0LF1LE_1RG1RF_1LA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_---1LD_0LE0LC_1LF1LE_1RG1RF_0LD1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LE0RD_---0LB_1LA0RB_0RG1LC_0RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_07 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RE0LD_1LE1LD_1RA1RG_0RC1RF_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_08 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LA1LD_0LE0LG_0LF1LE_1RC1RF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_09 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LA1LD_0LE0LG_1LC1LE_1RC1RF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_10 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LF0RD_---1LE_1LC0LD_1RG1RF_0LE1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_11 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE0LC_1LF1LE_1LA1LC_1RF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_12 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE0LC_1LF1LE_1LA1RC_0RE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_13 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE0LC_1LF1LE_1RA1RC_0RE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_14 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LF0RD_---0LE_1LF1LE_1RA1RD_0RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_15 : ~halts (TM_from_str "1RB1LA_1LC1LG_---1LD_0RE0LA_1RE1RF_0RB1RB_1RD0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_16 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA0RD_---1LE_1LF1RB_1RF0RG_1RG0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_17 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD1RC_0LE1LA_---0LF_1LG1LE_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_18 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD1RC_0LE1LA_---0LF_1LG1LE_1LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_19 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD1RC_0LE1LA_0LA0LF_---1LG_1RC1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_20 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD1RC_0LE1RA_1RC0LF_1LA1LG_---1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_21 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD0LA_0RG1LE_1LB1RF_---0LD_0RE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_22 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LB0LA_0RE1LC_0RF1RE_1RB0RG_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_23 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LB0LA_0RE1LC_0RF1RE_1RB0RG_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_127_24 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LC0LA_0RE1LF_0RF1RE_1LB1RG_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.
