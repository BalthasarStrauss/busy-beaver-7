(* IND7_106.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 106) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_106_00 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RD1RC_0RE1LB_0LF0RC_0LA1LA_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_01 : ~halts (TM_from_str "1RB0LG_0LC1LC_---1RD_0RE0RC_0LF0LA_1LA1RF_1LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_02 : ~halts (TM_from_str "1RB0LG_0LC1LE_0LD0RB_1LA1RD_1RC1RF_---0RE_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_03 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RF1LD_1LE1RA_1LC1RE_---0RA_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_04 : ~halts (TM_from_str "1RB0LG_0LC1RE_---0LD_1LA1RD_1RF0RB_0LC0LB_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_05 : ~halts (TM_from_str "1RB0LG_0LC1RE_---0LD_1LA1RD_1RF0RB_0LC1RF_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_06 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RE_1LE1LA_1RF1RE_0LA1LF_0LC1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_07 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RE_1LE1LA_1RF1RE_0LA1LF_1LE1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_08 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RF_1LE1LD_0LA1LE_1RE1RF_1LC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_09 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RF_1RE1LD_0LA1LE_1RE1RF_1LC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_10 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RC_0RE1LD_0LF0LE_0LA1RA_1LD1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_11 : ~halts (TM_from_str "1RB0LG_0RC0LG_1RD0RE_1LE1LA_1RF1RE_0LA1LF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_12 : ~halts (TM_from_str "1RB0LG_0RC0RD_0LD0LA_0LE1RB_---1RF_1LA1RF_1LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_13 : ~halts (TM_from_str "1RB0LG_0RC0RD_0LD0LA_0RE1RB_0LF---_1LA1RF_1LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_14 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD0LA_0RE1RB_---0LF_1LA1RF_1LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_15 : ~halts (TM_from_str "1RB0LG_0RC0RD_1RD---_0RE1RB_0LF0LC_1LA1RF_1LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_16 : ~halts (TM_from_str "1RB0LG_0RC0RD_1RD0LA_0LE1RB_---0LF_1LA1RF_1LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_17 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0LA_0LE---_0LF1RB_1LA1RF_1LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_18 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD1RC_0LD1LE_1LA0LG_---1RB_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_19 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA1RC_0RF1RE_---0RD_0LG0LC_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_20 : ~halts (TM_from_str "1RB0LG_0RC1RB_0RD1RF_0LE---_0LF1LG_1LA0LB_1LE1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_21 : ~halts (TM_from_str "1RB0LG_0RC1RD_0RD0LA_0LE0RB_0LF---_1LA1RF_1LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_22 : ~halts (TM_from_str "1RB0LG_0RC1RD_1RD0RE_1LE1LA_1RF1RE_0LA1LF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_23 : ~halts (TM_from_str "1RB0LG_1LB1LC_0RD1RF_0LG0LE_1LA1RE_---0RC_1LE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_106_24 : ~halts (TM_from_str "1RB0LG_1LC0LB_1RE1LD_1LA1LG_0RF0RE_1RF1RA_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.
