(* IND7_117.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 117) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_117_00 : ~halts (TM_from_str "1RB0RG_0LB1RC_0LD0LG_1RA0LE_1LF1LE_1LD1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_01 : ~halts (TM_from_str "1RB0RG_0LB1RC_0LD1RB_1RA0LE_1LF1LE_1LD1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_02 : ~halts (TM_from_str "1RB0RG_0LB1RC_0LD1RC_1RA0LE_1LF1LE_1LD1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_03 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RA0LD_1LE1LD_1LF1RA_1LC1RF_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_04 : ~halts (TM_from_str "1RB0RG_0LC0LF_0LD1LC_1LE1LD_1RF---_1RA1LF_0RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_05 : ~halts (TM_from_str "1RB0RG_0LC0LF_0RF0LD_1LE1LD_1LC1RE_1RA1LF_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_06 : ~halts (TM_from_str "1RB0RG_0LC0LF_0RF0LD_1LE1LD_1LC1RE_1RA1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_07 : ~halts (TM_from_str "1RB0RG_0LC0LF_1LF0LD_1LE1LD_1LC1RE_0RF1RA_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_08 : ~halts (TM_from_str "1RB0RG_0LC0LF_1LF0LD_1LE1LD_1LC1RE_0RF1RA_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_09 : ~halts (TM_from_str "1RB0RG_0LC0LF_1LF0LD_1LE1LD_1LC1RE_0RG1RA_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_10 : ~halts (TM_from_str "1RB0RG_0LC0LG_---0LD_1LE1LD_1LF1RE_1RA0LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_11 : ~halts (TM_from_str "1RB0RG_0LC0LG_0LD0RB_1LE1LD_1LF1RE_1RA0LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_12 : ~halts (TM_from_str "1RB0RG_0LC0LG_0LD1RC_1RA0LE_1LF1LE_1LD1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_13 : ~halts (TM_from_str "1RB0RG_0LC0LG_0RF0LD_1LE1LD_1LC1RE_---1LG_1RF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_14 : ~halts (TM_from_str "1RB0RG_0LC0LG_0RF0LD_1LE1LD_1LC1RE_1RA1LB_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_15 : ~halts (TM_from_str "1RB0RG_0LC0LG_0RF0LD_1LE1LD_1LC1RE_1RA1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_16 : ~halts (TM_from_str "1RB0RG_0LC0LG_0RG0LD_1LE1LD_1LF0RD_1LC1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_17 : ~halts (TM_from_str "1RB0RG_0LC0LG_0RG0LD_1LE1LD_1LF1LE_1LC1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_18 : ~halts (TM_from_str "1RB0RG_0LC0LG_0RG0LD_1LE1LD_1LF1RE_1LC0LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_19 : ~halts (TM_from_str "1RB0RG_0LC0LG_0RG0LD_1LE1LD_1LF1RF_1LC1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_20 : ~halts (TM_from_str "1RB0RG_0LC0LG_1LF0LD_1LE1LD_1LC1RE_0LG---_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_21 : ~halts (TM_from_str "1RB0RG_0LC0LG_1LF0LD_1LE1LD_1LC1RE_0RF1RA_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_22 : ~halts (TM_from_str "1RB0RG_0LC0LG_1LF0LD_1LE1LD_1LC1RE_0RG---_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_23 : ~halts (TM_from_str "1RB0RG_0LC0LG_1LF0LD_1LE1LD_1LC1RE_1LG---_0RA1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_117_24 : ~halts (TM_from_str "1RB0RG_0LC0LG_1LF0LD_1LE1LD_1LC1RE_1RF1LA_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
