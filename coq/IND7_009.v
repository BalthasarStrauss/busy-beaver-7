(* IND7_009.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 9) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_009_00 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1RC_1RE1RB_1LA1RE_1LD1LF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_01 : ~halts (TM_from_str "1RB0LF_0RC1LB_0LC0RD_1RE1LD_1LF0RG_---1LA_1RD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_02 : ~halts (TM_from_str "1RB0LF_0RC1LB_0LD0RG_1RE1LD_1LA0RG_---1LA_1RD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_03 : ~halts (TM_from_str "1RB0LF_0RC1LB_0RD0LC_1RE1LD_1LF0RG_---1LA_1RD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_04 : ~halts (TM_from_str "1RB0LF_0RC1LB_1LA0RD_1RE1RD_1RC1LE_---0LG_1RB1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_05 : ~halts (TM_from_str "1RB0LF_0RC1LB_1LA0RD_1RE1RD_1RC1LE_0LG1LA_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_06 : ~halts (TM_from_str "1RB0LF_0RC1LB_1LA0RD_1RE1RD_1RC1LE_1LG1LA_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_07 : ~halts (TM_from_str "1RB0LF_0RC1LB_1LA1RD_1LG0RE_1RC1RE_---1LA_1RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_08 : ~halts (TM_from_str "1RB0LF_0RC1LB_1RD0RD_1RE1LD_1LA0RG_---1LA_1RD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_09 : ~halts (TM_from_str "1RB0LF_0RC1LB_1RD1RE_1RE1LD_1LA0RG_---1LA_1RD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_10 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RF_0LD0LE_1LB1LE_1RG1RC_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_11 : ~halts (TM_from_str "1RB0LF_0RC1RE_0RD0RG_0RE1RD_1LA1RE_1LB1LF_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_12 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD---_0RE1LF_1LD1RE_1LD1LG_1LA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_13 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LA0RD_1RE1RD_0RC1LE_---1LG_0LB0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_14 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LA0RD_1RE1RD_0RC1LE_---1LG_0LB0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_15 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LA0RD_1RE1RD_0RC1LE_---1LG_0LE0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_16 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LA0RD_1RE1RD_0RC1LE_---1LG_1LA0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_17 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LA0RD_1RE1RD_0RC1LE_---1LG_1LB0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_18 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LA0RD_1RE1RD_0RC1LE_---1LG_1RC0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_19 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LA0RD_1RE1RD_0RC1LE_---1LG_1RF0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_20 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LA0RD_1RE1RD_0RC1LE_1LB1LG_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_21 : ~halts (TM_from_str "1RB0LF_1LC---_1LA0RD_1RE1RD_1RC1LE_0LG1LA_0RA0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_22 : ~halts (TM_from_str "1RB0LF_1LC---_1RD1LC_1LA0RE_1RC1RE_1LG1LA_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_23 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LA0RD_---1RE_1RF1RB_1LG1LF_0RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_009_24 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LC1LA_1RE1RD_1RA---_0LG0LB_0RG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.
