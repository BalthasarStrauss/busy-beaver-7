(* IND7_103.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 103) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_103_00 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0LA_1RC0LE_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_01 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0LC_0LE0RF_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_02 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0LC_0LE1RA_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_03 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD1RC_0LE0LF_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_04 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LA_0LD1RE_1LA1RD_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_05 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LA_0LD1RE_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_06 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD0LA_0RD0LE_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_07 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0LA_0LD0LE_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_08 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD---_1RE1RD_0LA1RG_0RG1LB_1LG0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_09 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD---_1RE1RD_0LA1RG_1LD1LB_1LG0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_10 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1RG_1LE1LC_1LA1LF_0LD---_0LA0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_11 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1RG_1LE1LC_1LA1LF_0LD---_0LA0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_12 : ~halts (TM_from_str "1RB0LF_0RC1RC_0LD0LG_0LE---_1LA1RE_1LE1LF_1RB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_13 : ~halts (TM_from_str "1RB0LF_0RC1RC_0LD0LG_0LE---_1LA1RE_1LE1LF_1RB0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_14 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD0LA_0LE0RA_1LA1RE_1LE1LF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_15 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD0RD_1RE1RD_0LA1LE_---1LG_1LD1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_16 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0RD_1RE1RD_0LA1LE_---1LG_1LD1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_17 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RD1LC_0LC1RE_1RD1RA_0LG1LA_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_18 : ~halts (TM_from_str "1RB0LF_1LC---_1LA0LD_1RD0RE_0LC0RC_1LG1LF_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_19 : ~halts (TM_from_str "1RB0LF_1LC0LB_1RE1LD_1LA1LF_---0RF_0RG0LC_1RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_20 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0RD_---1LA_0LA0LD_1LG1LF_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_21 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0RD_---1LA_0LA1RE_1LG1LF_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_22 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE1RD_---0RC_0LA1RE_1LG1LF_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_23 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LD1LC_1RE1RA_0RF1RD_0LG1LA_0LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_103_24 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LF0LD_1LA1RD_0RC1RG_1LD1LF_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.
