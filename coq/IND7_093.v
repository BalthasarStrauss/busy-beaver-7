(* IND7_093.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 93) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_093_00 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA0RG_---1LE_1LF1LE_0LA1RF_0LE1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RC_1LC1LD_1RG0RF_---1LA_0LA0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RC_1LC1LD_1RG1RF_---0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA---_1LE1LD_1LA1RE_0RG1RB_0LC0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA0LB_1LE1LD_1LA1RE_0LA0RG_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA0LB_1LE1LD_1LA1RE_0LA1RG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA0LF_1LE1LD_1LA1RE_0RG1RB_0RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA0LF_1LE1LD_1LA1RE_0RG1RB_1LE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA0LF_1LE1LD_1LA1RE_1RG1RB_0LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA0LF_1LE1LD_1LA1RE_1RG1RB_0RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA0LF_1LE1LD_1LA1RE_1RG1RB_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA0LF_1LE1LD_1LA1RE_1RG1RB_1RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA0LG_1LE1LD_1LA1RE_0LA1RG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA0RG_1LE1LD_1LA1RE_1RC1RB_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA1RC_1LE1LD_1LA1RE_0LA0RG_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_15 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA1RC_1LE1LD_1LA1RE_0LA1RG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_16 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA1RC_1LE1LD_1LA1RE_0RG1RB_0RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_17 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA1RC_1LE1LD_1LA1RE_0RG1RB_1LE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_18 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA1RC_1LE1LD_1LA1RE_1LB0RG_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_19 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA1RC_1LE1LD_1LA1RE_1LB1RG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_20 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA1RC_1LE1LD_1LA1RE_1RG1RB_0RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_21 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA1RC_1LE1LD_1LA1RE_1RG1RB_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_22 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA1RC_1LE1LD_1LA1RE_1RG1RB_1RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_23 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA1RG_1LE1LD_1LA1RE_1RC1RB_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_093_24 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD0RG_1LE1LD_1LA1RE_---1RB_0LC1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.
