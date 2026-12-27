(* IND7_148.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 148) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_148_00 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LF0LD_1LE1LD_1LC1RE_1RF0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_01 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RA0LD_1LE1LD_1LC1RE_---0RB_1RC0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_02 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD1RC_1RF0LE_1LC1LE_0RB0RA_1RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_03 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LF0LD_1LE1LD_1LC1RE_1RA0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_04 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RA0LD_1LE1LD_1LC1RE_---1LG_0RC0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_05 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LE0LD_1LC1LD_1RA1RE_---0LG_1RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_06 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LD1LC_1LE1RD_1RF0LC_---0RA_0LB1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_07 : ~halts (TM_from_str "1RB1RF_0LC1LF_1LD1RC_1RF0LE_1LC1LE_1RG0RA_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_08 : ~halts (TM_from_str "1RB1RF_0LC1LG_1LD1LC_1LE1RD_1RF0LC_---0RA_0LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_09 : ~halts (TM_from_str "1RB1RF_0LC1RA_0LD1LB_1RE1LD_0RC1LG_0RB0LE_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_10 : ~halts (TM_from_str "1RB1RF_0LC1RA_0LD1LB_1RE1LD_1LB1LG_0RB0LE_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_11 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LD1LC_1LE1LB_0RB---_0RC0LG_1RE1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_12 : ~halts (TM_from_str "1RB1RF_0LC1RB_0LF0LD_1LE1LD_1LC1RE_1RF0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_13 : ~halts (TM_from_str "1RB1RF_0LC1RB_1LF0LD_1LE1LD_1LC1RE_1RA0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_14 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RA0LD_1LE1LD_1LC1RE_---0LG_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_15 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RA0LD_1LE1LD_1LC1RE_---0LG_1RA0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_16 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RF0LD_1LE1LD_1LC1RE_0RG0RA_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_17 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RF0LD_1LE1LD_1LC1RE_0RG0RA_1LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_18 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RF0LD_1LE1LD_1LC1RE_0RG0RA_1LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_19 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RF0LD_1LE1LD_1LC1RE_0RG0RA_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_20 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RF0LD_1LE1LD_1LC1RE_0RG0RA_1RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_21 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RF0LD_1LE1LD_1LC1RE_1RG0RA_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_22 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RF0LD_1LE1LD_1LC1RE_1RG0RA_1LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_23 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RF0LD_1LE1LD_1LC1RE_1RG0RA_1LE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_148_24 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RF0LD_1LE1LD_1LC1RE_1RG0RA_1RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.
