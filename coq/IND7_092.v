(* IND7_092.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 92) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_092_00 : ~halts (TM_from_str "1RB0LD_0RC0RG_0RD1RG_0LE1LA_0LF---_1LG1LF_1RC1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA1RC_1LB1LD_0RG0RF_---1RB_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_02 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA1RC_1LC1LD_1RG0RF_---1LA_0LA0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_03 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA1RC_1LC1LD_1RG1RF_---0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1RC_1LE1LD_1LA1RE_0LA0RG_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1RC_1LE1LD_1LA1RE_0LA1RG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_06 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1RC_1LE1LD_1LA1RE_0RG1RB_0RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1RC_1LE1LD_1LA1RE_0RG1RB_1LE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_08 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1RC_1LE1LD_1LA1RE_1LB0RG_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1RC_1LE1LD_1LA1RE_1LB1RG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1RC_1LE1LD_1LA1RE_1RG1RB_0RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_11 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1RC_1LE1LD_1LA1RE_1RG1RB_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_12 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1RC_1LE1LD_1LA1RE_1RG1RB_1RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_13 : ~halts (TM_from_str "1RB0LD_1LC0RG_---1RD_0LE1LA_0LF1LE_1LG1RG_1RF1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_14 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LA1RC_---1LE_1LF1LE_1LA1RF_0RE1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_15 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LA1RC_1LE1RD_1RB0LF_1LD1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_16 : ~halts (TM_from_str "1RB0LD_1LC1LE_1LA1RC_1LC1LD_1RG1RF_---0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_17 : ~halts (TM_from_str "1RB0LD_1LC1LF_0LA1RC_1LE1LD_1LA1RE_0LA1RG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_18 : ~halts (TM_from_str "1RB0LD_1LC1LF_0LA1RC_1LE1LD_1LA1RE_1LB1RG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_19 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RE0LD_1LB1LD_0RG0RF_---1RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_20 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RF_1LE1LD_0LA1RE_0LC0RG_1RG1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_21 : ~halts (TM_from_str "1RB0LD_1RC0LD_0LA1RE_1LE1LD_0LF0LG_1LC1RB_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_22 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD1RG_0LE1LA_0LF---_1LG1LF_1RC1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_23 : ~halts (TM_from_str "1RB0LD_1RC0RC_0LA0LG_1LE1LD_1LF---_1LA1RF_0RG1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_092_24 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA0RE_---1RE_0LF1LA_1LG1LF_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
