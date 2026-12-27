(* IND7_049.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 49) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_049_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_0RD0RA_1LE1LF_1RF---_1LG0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_01 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0LF_0LE1LE_0RG0RC_1LD1RG_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_02 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0LG_0LF0LE_---1LD_0RG0RC_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_03 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_---0LE_---1LF_1LG0LE_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_---0LE_---1LF_1LG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_05 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_---0LE_---1LF_1RG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_06 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_---1RE_---1LF_1LG0LE_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_07 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_---1RE_---1LF_1LG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_08 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_---1RE_---1LF_1RG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_09 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_---1RE_0LE1LF_1LG0LD_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_10 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_---1RE_0LE1LF_1LG0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_11 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_---1RE_0LE1LF_1RG0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_12 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LE1LE_0RG0RF_1LD0LC_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_13 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LE1LE_0RG0RF_1LD0LF_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_14 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LE1RD_---1LF_1LG0LE_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_15 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LE1RD_---1LF_1RG0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_16 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LE1RD_---1LF_1RG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_17 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_---1LD_0LG0RC_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_18 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_---1LD_0RA1LG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_19 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_---1LD_0RG0RC_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_20 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_---1LD_0RG0RC_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_21 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_---1LD_0RG0RC_1LF0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_22 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_---1LD_0RG0RC_1RG1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_23 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_---1LD_0RG0RF_0RA0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_049_24 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_---1LD_0RG0RF_0RA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.
