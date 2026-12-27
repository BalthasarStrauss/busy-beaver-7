(* IND7_102.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 102) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_102_00 : ~halts (TM_from_str "1RB0LF_0RC---_0LC0RD_1RE1RD_0LA1LE_1LD1LG_0LF1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_01 : ~halts (TM_from_str "1RB0LF_0RC---_0LC0RD_1RE1RD_0LA1LE_1LD1LG_1LD1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_02 : ~halts (TM_from_str "1RB0LF_0RC---_0LC0RD_1RE1RD_0LA1LE_1LD1LG_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_03 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RD_1RE1RD_0LA1LE_1LD1LG_1LC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_04 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RD_1RE1RD_0LA1LE_1LD1LG_0LC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_05 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RD_1RE1RD_0LA1LE_1LD1LG_0LF1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_06 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RD_1RE1RD_0LA1LE_1LD1LG_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_07 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RG_1LE1LD_0LA1LE_1LC1LA_1RE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_08 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RC_0LE0RA_1LF1LE_0LG0LE_1RB0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_09 : ~halts (TM_from_str "1RB0LF_0RC0LA_0LD0RB_1LE---_0LA1LC_1LG1LF_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_10 : ~halts (TM_from_str "1RB0LF_0RC0LB_1LD0RD_1RE1RD_0LA1LE_1LD1LG_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_11 : ~halts (TM_from_str "1RB0LF_0RC0LF_0LD0RD_1RE1RD_0LA1LE_---1LG_1LD1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_12 : ~halts (TM_from_str "1RB0LF_0RC0LF_1LD0RD_1RE1RD_0LA1LE_---1LG_1LD1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_13 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD1LC_0LC1RE_1RD1RA_0LG1LA_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_14 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD1RA_0LE1RC_1RD1LE_0LG1LA_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_15 : ~halts (TM_from_str "1RB0LF_0RC0RD_0LD0LA_1LE1RB_---0LF_1LG1LF_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_16 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA---_0RE1RB_0LF0LC_1LG1LF_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_17 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA---_0RE1RB_0LF0LG_1LG1LF_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_18 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RC_0RE0RG_0LF0LC_1LC1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_19 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RC_0RE1RG_0LF0LC_1LC1LF_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_20 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD0RD_1RE1RD_0LA1LE_0LB1LG_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_21 : ~halts (TM_from_str "1RB0LF_0RC0RE_1RD1LC_0LC1RE_1RD1RA_0LG1LA_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_22 : ~halts (TM_from_str "1RB0LF_0RC0RE_1RD1RA_0LE1RC_1RD1LE_0LG1LA_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_23 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0LA_0LD1RE_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_102_24 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0LA_0LE---_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.
