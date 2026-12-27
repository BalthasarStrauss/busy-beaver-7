(* IND7_131.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 131) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_131_00 : ~halts (TM_from_str "1RB1LD_0LC1RB_0RE1LA_0LE0LD_1RF0LG_0RB---_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_01 : ~halts (TM_from_str "1RB1LD_0LC1RB_0RE1LD_0LE0LD_1RF0LG_0RB---_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_02 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RC1LA_0LE0LD_0LF0LC_0RG---_1RF0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_03 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RC1LA_0LE0LD_0LF0LC_0RG---_1RF1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_04 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RC1LA_0LE0LD_0LF0LC_0RG---_1RF1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_05 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RC1LA_0LE0LD_0LF0RB_1RG---_0RF0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_06 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RC1LA_0LE0LD_0LF0RB_1RG---_0RF1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_07 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RC1LA_0LE0LD_0LF0RB_1RG---_0RF1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_08 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RC1LA_0LE0LD_0LF1RC_1RG---_0RF0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_09 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RC1LA_0LE0LD_0LF1RC_1RG---_0RF1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_10 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RC1LA_0LE0LD_0LF1RC_1RG---_0RF1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_11 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RC1LA_0LE0LD_1RF0LC_0RG---_1RF0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_12 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RC1LA_0LE0LD_1RF0LC_0RG---_1RF1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_13 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RC1LA_0LE0LD_1RF0LC_0RG---_1RF1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_14 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RC1LA_0LE0LD_1RF0RG_0RE---_0LB1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_15 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RF1LA_0LE0LD_0LB0LG_0RC---_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_16 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RF1LA_0LE0LD_0LF0LG_0RC---_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_17 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RF1LA_0LE0LD_0RB0LG_0RC---_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_18 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RF1LA_0LE0LD_1RF0LG_0RC---_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_19 : ~halts (TM_from_str "1RB1LD_0RC0RD_0LD1RF_0LE0LA_1RA1LF_1RG1LE_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_20 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD1RC_1RE0LF_1LD1RE_1LA1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_21 : ~halts (TM_from_str "1RB1LD_0RC1RB_0LD0LF_1RC0LE_---1LA_1RG1LF_1LF0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_22 : ~halts (TM_from_str "1RB1LD_1LB1RC_1RC1LA_0LE0LD_1RF1RG_0RE---_0LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_23 : ~halts (TM_from_str "1RB1LD_1LC0LB_1RE0RA_1LA1LD_1RB0RF_0RG---_1RG0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_131_24 : ~halts (TM_from_str "1RB1LD_1LC0LB_1RE0RA_1LA1RC_1RB0RF_0RG---_1RG0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.
