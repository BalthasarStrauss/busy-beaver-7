(* IND7_108.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 108) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_108_00 : ~halts (TM_from_str "1RB0RA_0RC1RC_0LD0LA_1LE---_1RB0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_01 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD0LA_1LE1RD_1LA0LF_1LD1LF_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_02 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD0LA_1LE1RD_1RB0LF_1LD1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_03 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD0LE_1LE1RD_1RB0LF_1LD1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_04 : ~halts (TM_from_str "1RB0RB_0LC0LA_1RF0LD_1LE1LD_1LC1RE_1RB0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_05 : ~halts (TM_from_str "1RB0RB_0LC0LF_0LF0LD_1LE1LD_1LC1RE_1RG1RA_0RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_06 : ~halts (TM_from_str "1RB0RB_0LC0LG_---0LD_1LE1LD_1LF1RE_1RA0LD_0RF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_07 : ~halts (TM_from_str "1RB0RB_0LC0LG_1LF0LD_1LE1LD_1LC1RE_0RG---_0RC1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_08 : ~halts (TM_from_str "1RB0RB_0LC0LG_1LG0LD_1LE1LD_1LF---_1LC1RF_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_09 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RA0LD_1LE1LD_1LF---_1LC1RF_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_10 : ~halts (TM_from_str "1RB0RB_0LC1LF_1LD1RC_1RF0LE_1LC1LE_1RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_11 : ~halts (TM_from_str "1RB0RB_0LC1RA_1LC0LD_1LE1LF_1LA1LD_1LG1LA_1RD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_12 : ~halts (TM_from_str "1RB0RB_0RC1RA_0LD0LE_1LC1RD_1LF1LE_1RA1LG_1RD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_13 : ~halts (TM_from_str "1RB0RB_1LC0LB_1RE1LD_1LA0LC_0RA0RF_0RG---_1RG0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_14 : ~halts (TM_from_str "1RB0RB_1RC1LB_0LB1RD_1RC1RE_1RA0LF_0LG1LE_1LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_15 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LD0RG_1LE1LD_0LF0RD_1LB---_0RA0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_16 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LD0RG_1LE1LD_0LF1LE_1LB---_0RA0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_17 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LD1LC_1RG0LE_---1LF_1LB1LD_0RA0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_18 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LD1LC_1RG0LE_---1LF_1LB1LD_0RA1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_19 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LD1LC_1RG0LE_1LA1LF_1LA1LD_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_20 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LD1LG_---0LE_1RB1LF_0LG1LD_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_21 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LD1LG_0LF0LE_---1LD_0LG1LF_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_22 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LD1LG_0LF0LE_---1LD_1LA1LF_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_23 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LD1LG_0LG0LE_---1LF_1RB1LD_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_108_24 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LD1LG_1LF0LE_---1LD_0LA0RE_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
