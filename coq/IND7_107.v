(* IND7_107.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 107) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_107_00 : ~halts (TM_from_str "1RB0LG_1LC0LC_---0LD_1RE1LD_0RF0RC_1RA1RF_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LD1RC_---0LE_0RA1RF_1LA1RF_1LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF0LD_1LA1RD_0RC1RB_1LD1LF_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF0LD_1LA1RD_0RC1RB_1LD1LF_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RD1RC_0LE1LF_---0LF_0RA1LA_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0LD_1LA1RD_0RC1RB_0LA---_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_06 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LA1RD_---1RE_1LB0RF_0RG1RF_1RC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_07 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LA1RD_---1RE_1LE0RF_0RG1RF_1RC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_08 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LA1RD_0LB1RE_1LB0RF_1RC1RF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_09 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LA1RD_0LB1RE_1LE0RF_1RC1RF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_10 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LA1RD_0LB1RE_1RD0RF_1RC1RF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_11 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LF0RD_1RE1RD_1RC1LE_0RD0LA_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_12 : ~halts (TM_from_str "1RB0LG_1LC1LE_0LG0LD_1LA1RD_0RC1RF_---0RE_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_13 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LE1RD_0LA0RC_1LF1LC_1LA1LG_0LE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_14 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD1RB_0LE0LF_1LF1LE_1LA1RF_---1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_15 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD1RB_0LE0LF_1LF1LE_1LA1RF_---1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_16 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LD1RC_---0LE_0RA1RF_1LA1RF_1LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_17 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD---_1LE1LD_1RF1RA_0RG1RE_0LC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_18 : ~halts (TM_from_str "1RB0LG_1RC0RE_1RD1RC_0LE1LF_---0LF_0RA1LA_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_19 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RE_---0LB_1RF1RE_0LG1RD_1LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_20 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RE_0LG0LB_1RF1RE_---1RD_1LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_21 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RC1LB_0LE0LD_1RF0LC_0RG0LA_1RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_22 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RC1LB_0LE0LD_1RF0RG_0RE0LA_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_23 : ~halts (TM_from_str "1RB0RA_0LC1RD_1RB1LC_1RB1RE_1RA0LF_0LG1LE_1LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_107_24 : ~halts (TM_from_str "1RB0RA_0RC1RC_0LD0LA_0LE---_1LF1RE_1RB0LG_1LE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
