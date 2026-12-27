(* IND7_016.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 16) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_016_00 : ~halts (TM_from_str "1RB0RE_1LB0LC_0RD1LG_1RA---_0RF1RE_1RD0RF_1LB0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_01 : ~halts (TM_from_str "1RB0RE_1LB0LC_1LD1LC_0RE1LF_1RA1RE_---0RG_1LB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_02 : ~halts (TM_from_str "1RB0RE_1LB1LC_0LD0LG_0RD1RA_1RF1RE_0RA1LF_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_03 : ~halts (TM_from_str "1RB0RE_1LB1LC_0RD1LA_1LG1RE_---1RF_0RC0RF_0LD1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_04 : ~halts (TM_from_str "1RB0RE_1LC0LD_0RA0RD_---1LB_1RF1LE_1LB0RG_1RE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_05 : ~halts (TM_from_str "1RB0RE_1LC0RE_---0LD_1RE1LC_1RF1RE_0LG1LF_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_06 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RD1RC_1LE0RG_0LF1RD_---0LB_1RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_07 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RD1RC_1LE0RG_0LF1RG_---0LB_0LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_08 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RD1RC_1LE0RG_0LF1RG_---0LB_0RA1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_09 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RD1RC_1LE0RG_0LF1RG_---0LB_1RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_10 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LD1RC_0RA0LB_0RG0RF_---1RE_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_11 : ~halts (TM_from_str "1RB0RE_1LC1LF_0RA0LD_1LB1LD_1RA1RE_---0RG_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_12 : ~halts (TM_from_str "1RB0RE_1LC1LG_---0LD_1RE1LC_1RF1RE_0LG1LF_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_13 : ~halts (TM_from_str "1RB0RE_1LC1RB_---0LD_0LE1LD_0RE1RF_0LG1RG_0RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_14 : ~halts (TM_from_str "1RB0RE_1LC1RB_---0LD_0LE1LD_0RE1RF_1RB1RG_0RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_15 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RA0LD_1LB1LD_---0RF_1RG1RE_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_16 : ~halts (TM_from_str "1RB0RE_1LC1RC_0RD1RC_1LE0RA_0LF1RD_---0LG_1LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_17 : ~halts (TM_from_str "1RB0RE_1RC0RC_1RD1RG_1LE1RC_0LF1LE_0RA1LA_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_18 : ~halts (TM_from_str "1RB0RF_0LC---_1LE0LD_1LB0RD_0RA1LE_1RG1RF_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_19 : ~halts (TM_from_str "1RB0RF_0LC0LD_1LB1RC_1LE1LD_0RF1LG_1RA1RF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_20 : ~halts (TM_from_str "1RB0RF_0LC0RF_---1LD_0LE0LC_0RA1LE_1RG1RF_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_21 : ~halts (TM_from_str "1RB0RF_0LC1RA_---1LD_1LE0LC_0RB0RC_1RG1RF_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_22 : ~halts (TM_from_str "1RB0RF_0LC1RA_---1LD_1RE0LC_0RB1LE_1RG1RF_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_23 : ~halts (TM_from_str "1RB0RF_0RC1LB_0LD1RA_1RC0LE_---1LD_1RG1RF_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_016_24 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LB1LC_0RE1RD_1LF1RA_0LG1RE_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.
