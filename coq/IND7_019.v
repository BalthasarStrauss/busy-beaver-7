(* IND7_019.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 19) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_019_00 : ~halts (TM_from_str "1RB0RG_1LB0LC_0LD---_1RE0LE_1LF1LE_0RA1RF_1RD1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_01 : ~halts (TM_from_str "1RB0RG_1LC---_0LD0LC_0RE0LA_1RE0RF_1RA1RF_1RG1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_02 : ~halts (TM_from_str "1RB0RG_1LC---_0LD0LC_1RE0LE_1LF1LE_0RA1RF_1RD1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_03 : ~halts (TM_from_str "1RB0RG_1LC---_0RF0LD_1LE1LD_0LC1RE_0RA0RG_1RG1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_04 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_0LC1LE_1LF1LE_0RA1RF_1LB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_05 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_0LC1LE_1LF1LE_0RA1RF_1RC1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LC0LD_1LE1LD_0RB1RF_0RE1RF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_07 : ~halts (TM_from_str "1RB0RG_1LC1LB_0RD1RC_1LE0RF_0LE0LB_0LF1RA_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_08 : ~halts (TM_from_str "1RB0RG_1LC1LB_0RD1RC_1LE0RF_0LE0LB_0RA1RA_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_09 : ~halts (TM_from_str "1RB0RG_1LC1LB_0RD1RC_1LE0RF_0LE0LB_1RB1RA_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_10 : ~halts (TM_from_str "1RB0RG_1LC1LB_0RE1RD_0RC1RD_1LF0RG_0LF0LB_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_11 : ~halts (TM_from_str "1RB0RG_1LC1LC_---1LD_0LE0LB_0RF0RA_1RA1LF_1RF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_12 : ~halts (TM_from_str "1RB0RG_1LC1LF_---1LD_1LE0LC_0LF1LE_0RF1RA_1RE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_13 : ~halts (TM_from_str "1RB0RG_1LC1LF_---1LD_1RE0LC_0LF1LE_0RF1RA_1RE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_14 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD1LC_1RF0LE_0RD1LD_0LB0RA_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_15 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD1LC_1RF0LE_0RD1LD_1RB0RA_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_16 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD1LC_1RF0LE_0RD1LD_1RB0RF_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_17 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD1LC_1RF0LE_0RE1LD_0LB0RA_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_18 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD1LC_1RF0LE_0RE1LD_1RB0RA_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_19 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD1LC_1RF0LE_0RE1LD_1RB0RF_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_20 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RF0LD_1LE1LD_1LB0LF_---0RA_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_21 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LE0LD_0LE1LD_0RF0RB_1RG---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_22 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LE0LD_0LE1LD_1RF0RB_1LA---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_23 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LF0LD_0LE1LD_0RB0LA_0RA---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_019_24 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LF0LD_0LE1LD_1RC0LF_---0RG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
