(* IND7_143.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 143) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_143_00 : ~halts (TM_from_str "1RB1RA_0LC1RE_---0LD_1RE1LC_0LF0RA_1LG1LF_1LD1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_01 : ~halts (TM_from_str "1RB1RA_0LC1RE_0LD1LC_0LE0LA_1RF0RG_0RA---_1LD0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_02 : ~halts (TM_from_str "1RB1RA_0LC1RE_0LE0LD_1LC1LD_1RF0RG_0RA---_0RD0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_03 : ~halts (TM_from_str "1RB1RA_0LC1RE_0LE0LD_1LC1LD_1RF0RG_0RA---_1LC0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_04 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LD1LC_1RE0LF_1RG1RD_0LB1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_05 : ~halts (TM_from_str "1RB1RA_0LC1RE_1RA0LD_1LB1LG_1RF1LE_0RB0RA_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_06 : ~halts (TM_from_str "1RB1RA_0LC1RE_1RA0LD_1LB1LG_1RF1LE_1LA0RA_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_07 : ~halts (TM_from_str "1RB1RA_0LC1RE_1RA0LD_1LB1LG_1RF1LE_1RA0RA_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_08 : ~halts (TM_from_str "1RB1RA_0LC1RE_1RA0LD_1LB1LG_1RF1LE_1RD0RA_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_09 : ~halts (TM_from_str "1RB1RA_0LC1RF_0LF1LD_1LE1LD_1LC0LC_1RG0RE_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_10 : ~halts (TM_from_str "1RB1RA_0LC1RF_1LD1LC_1LE0LE_0LF0LA_1RG0RD_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_11 : ~halts (TM_from_str "1RB1RA_0LC1RF_1LD1LC_1LE0LE_0LF1LC_1RG0RD_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_12 : ~halts (TM_from_str "1RB1RA_0LC1RF_1LD1LC_1LE0LE_0LF1RB_1RG0RD_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_13 : ~halts (TM_from_str "1RB1RA_0LC1RG_1RF0LD_1RE1LF_0RC0RA_0LD1LD_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_14 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0LC_0LE1RE_1RG0LF_1LB1LE_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_15 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RA_0LE---_1RG0LF_1LD1LE_0RA1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_16 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RA_0LE0LF_1LE0LF_1LG1LD_0LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_17 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RA_0LE1LG_1LE0LF_1RC0RD_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_18 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RA_0LE1LG_1LE0LF_1RC1LE_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_19 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RA_1RC0LE_1LE0LF_1LG1LE_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_20 : ~halts (TM_from_str "1RB1RA_0RC1RD_0LD1LC_0LE1RF_0LA1LE_1RG0LC_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_21 : ~halts (TM_from_str "1RB1RA_0RC1RG_0LD0RA_0LE1LD_1RF1LE_0RC1RD_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_22 : ~halts (TM_from_str "1RB1RA_1LC0RC_0LD1LC_0LE1LD_1RF0LA_1RF0RG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_23 : ~halts (TM_from_str "1RB1RA_1LC0RC_0LD1LC_0LE1LD_1RF1RB_1RF0RG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_143_24 : ~halts (TM_from_str "1RB1RA_1LC0RD_---1LD_0LE1LD_0LF1LE_1RF0RG_1LB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
