(* IND7_046.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 46) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_046_00 : ~halts (TM_from_str "1RB1RA_1LC1RG_---0LD_0LE0LF_1LF1LE_0RB0RA_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_01 : ~halts (TM_from_str "1RB1RA_1LC1RG_---0LD_0LE1LB_0RF0RA_1RE1LF_1LF1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_02 : ~halts (TM_from_str "1RB1RA_1LC1RG_---0LD_0LE1LC_0RF0RA_1RE1LF_1LB1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_03 : ~halts (TM_from_str "1RB1RA_1LC1RG_---0LD_0LE1LC_0RF0RA_1RE1LF_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_04 : ~halts (TM_from_str "1RB1RA_1LC1RG_---0LD_0LE1LC_0RF0RA_1RE1LF_1LG1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_05 : ~halts (TM_from_str "1RB1RA_1LC1RG_---0LD_0LE1LC_0RF0RA_1RE1LF_1LG1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_06 : ~halts (TM_from_str "1RB1RA_1LC1RG_1LD1RC_---0LE_1LF1LE_0RG1RC_0RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_07 : ~halts (TM_from_str "1RB1RA_1RC---_1RD1LC_1LE0RA_1LF0LF_0RD0RG_0LG1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_08 : ~halts (TM_from_str "1RB1RA_1RC---_1RD1LC_1LE0RA_1LG0LF_0LD0LG_0RD0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_09 : ~halts (TM_from_str "1RB1RA_1RC---_1RD1LC_1RE0RA_0LE1LF_1LG0LG_0RD0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_10 : ~halts (TM_from_str "1RB1RA_1RC0LA_1LD0LG_0RG0LE_1RA0LF_0LC1LF_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_11 : ~halts (TM_from_str "1RB1RA_1RC0LA_1LD1LC_0RF0LE_0RA0LC_---0RG_1RE1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_12 : ~halts (TM_from_str "1RB1RA_1RC0LA_1LD1LG_0RD0LE_0RB0LF_0LC1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_13 : ~halts (TM_from_str "1RB1RA_1RC0LA_1RD1LC_0LE0RA_---1LF_1LG0LE_0RD0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_14 : ~halts (TM_from_str "1RB1RA_1RC0LA_1RD1LC_0LE0RA_---1LF_1LG0LE_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_15 : ~halts (TM_from_str "1RB1RA_1RC0LA_1RD1LC_0LE0RA_---1LF_1RG0LE_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_16 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RC_1LE1LD_0RF0LG_0RA1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_17 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RC_1LE1LD_0RF1LG_0RA1RF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_18 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RC_1LE1LD_0RF1RC_0RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_19 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD1LD_1RG1LB_0LF1LG_0RG---_0RD0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_20 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD1LC_1LB0RA_0LG0LF_---1LB_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_21 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD1LC_1LE0RA_0LG1LF_---0LD_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_22 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD1LC_1LE0RA_1LG0LB_---1LE_0RD0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_23 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD1LC_1LE0RA_1LG0LB_---1LE_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_046_24 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD1LC_1LE0RA_1LG1LF_---0LD_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
