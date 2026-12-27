(* IND7_012.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 12) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_012_00 : ~halts (TM_from_str "1RB0LG_1LB1LC_0RD0RC_1RF1RE_1LA1RD_0LB0RA_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_01 : ~halts (TM_from_str "1RB0LG_1LB1LC_0RD0RC_1RF1RE_1LA1RD_0LB0RE_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_02 : ~halts (TM_from_str "1RB0LG_1LB1RC_0RB0RD_1LA1LE_0LF0LD_---1LD_0RD0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_03 : ~halts (TM_from_str "1RB0LG_1LB1RC_0RB0RD_1LA1LE_0LF0LD_---1LD_1LB0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_04 : ~halts (TM_from_str "1RB0LG_1LB1RC_1LA1RD_0RE0RD_1LF1LG_0LE---_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_05 : ~halts (TM_from_str "1RB0LG_1LB1RC_1LF0RD_1RE1RD_0RC1LE_1LG---_1LB1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_06 : ~halts (TM_from_str "1RB0LG_1LC---_0RD1LC_1LA0RE_1RF1RE_1RD1LF_1RB1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_07 : ~halts (TM_from_str "1RB0LG_1LC0LA_0RD1LC_1LB0RE_1RF1RE_1RD1LF_---1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_08 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1RD_1LA0RD_1LE1LF_1LA1RC_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0LD_1LA1LC_1RF1RE_1RB1LF_0RA1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0LD_1LA1LC_1RF1RE_1RB1LF_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0LD_1LA1LC_1RF1RE_1RB1LF_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0LD_1LA1LC_1RF1RE_1RB1LF_0RF1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_---1LD_0LE0LC_1RF1RE_0LG1LF_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_0LE0LC_0RA0RE_1RG1RF_1RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_15 : ~halts (TM_from_str "1RB0LG_1LC0RG_---0LD_0LE0LF_0RF1LE_0RA1LB_1RF1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_16 : ~halts (TM_from_str "1RB0LG_1LC1LB_0RC0RD_1LA0RE_1RF1RE_1RD1LF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_17 : ~halts (TM_from_str "1RB0LG_1LC1LC_0RD1LC_1LG0RE_1RF1RE_1RD1LF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_18 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RG_1LF1LE_---0LD_0RC1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_19 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD1RD_1LE1RC_0LF---_0RG1LF_0RC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_20 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD1RD_1LE1RC_0LF---_1RB1LF_0RC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_21 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD1LC_0RD1RE_1RF0RB_1LG0RB_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_22 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD1LC_0RD1RE_1RF0RB_1LG1LD_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_23 : ~halts (TM_from_str "1RB0LG_1RC1RB_0RD1LE_1LE0LB_0LF1LG_0LA1LF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_012_24 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1LE_0LF0RC_1RD1LG_0LA1LF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.
