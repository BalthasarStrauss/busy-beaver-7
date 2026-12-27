(* IND7_077.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 77) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_077_00 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD1LD_1LF0LE_---1LC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_01 : ~halts (TM_from_str "1RB1LD_0RC0RF_0RD0RB_1LE0RG_0RA0LA_---1RA_1RE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_02 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RF_0LA1LB_0RE0RB_1RC1RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_03 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RF_1LG0LE_---1RF_0LC1RA_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_04 : ~halts (TM_from_str "1RB1LE_1RC1RB_1RD1LC_1LA0RB_1LG0LF_---1LE_0RD0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_05 : ~halts (TM_from_str "1RB1LE_1RC1RB_1RD1LC_1LA0RB_1LG0LF_---1LE_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_06 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD1RA_0RC0LE_---0LF_0LG1RC_0RD1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_07 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD1RB_1RE0RA_0LF0LC_1LD1LE_1LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_08 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD0RA_1LE---_1RF1LD_0RB1RA_0LA0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_09 : ~halts (TM_from_str "1RB1LG_1LB1LC_0RD0LB_1RE0LC_---0RF_1RA1RF_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_10 : ~halts (TM_from_str "1RB1LG_1RC1LA_0RD1LC_1LB0RE_1RF1RE_1RD1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_11 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RA_0RE0LG_0RF1RC_1LF1LD_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_12 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RG_0RE1LF_1RC1RA_1LF0LD_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_13 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_0LE1RC_1LE1LF_0LG0LE_0RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_14 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_0RE0LF_0RF1RG_1LF1LD_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_15 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD1LE_1LD0LE_0RF1LG_1RF0RA_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_16 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RG_0RE1LF_1RC1LF_1LF0LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_17 : ~halts (TM_from_str "1RB1RA_0RC1LB_1RD0RA_0LE1RG_0RC1LF_1LF0LE_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_18 : ~halts (TM_from_str "1RB1RA_0RC1RE_1LD1LE_1LC---_0RA1RF_0RG0RF_1LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_19 : ~halts (TM_from_str "1RB1RA_1LC1RG_1LD1RC_---0LE_0LF1LE_0RG0LG_0RA0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_20 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_1LF1LE_---0LF_0RC0RG_1LC1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_21 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0RE1LE_1LF0LD_0LG---_0RB0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_22 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF1LE_---0LD_1LA1LG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_23 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF1LE_0LG0LD_1LE---_0RB0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_077_24 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF1LE_1RG0LD_0RA---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
