(* IND7_096.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 96) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_096_00 : ~halts (TM_from_str "1RB0LE_0RC0LF_0LD0LA_1LA1RD_1LD1LE_0RG1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_01 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RG_0LA0LG_1LF1LE_1LA1RF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_02 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RG_0LA0LG_1LF1LE_1LA1RF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_03 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RG_0LA1RD_1LF1LE_1LA1RF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_04 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RG_0LA1RD_1LF1LE_1LA1RF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_05 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RG_0LA1RD_1LF1LE_1LA1RF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_06 : ~halts (TM_from_str "1RB0LE_0RC0RD_0LD0RB_1LA0LA_1LF1LE_1LG---_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LA_1LA1RD_1LD1LE_---0LG_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LA_1LA1RD_1LD1LE_---0RG_0LA1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LA_1LA1RD_1LD1LE_---0RG_1LB1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LA_1LA1RD_1LD1LE_---1LG_0RG1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LA_1LA1RD_1LD1LE_---1RG_0RC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LA_1LA1RD_1LD1LE_0RG0LF_1RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LA_1LA1RD_1LD1LE_0RG1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_14 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LA_1LA1RD_1LD1LE_1RG0LF_0RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_15 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LA_1LA1RD_1LD1LG_---1RB_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_16 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LA_1LA1RD_1LF1LE_1LD0RG_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_17 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LA_1LA1RG_1LD1LE_---1RB_1LA1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_18 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LA_1LA1RG_1LD1LE_---1RB_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_19 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LF_1LA1RD_1LD1LE_0LG1RB_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_20 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LF_1LA1RD_1LD1LE_0LG1RB_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_21 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LF_1LA1RD_1LD1LE_0RG1RB_0LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_22 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LF_1LA1RD_1LD1LE_1LG1RB_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_23 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LF_1LA1RD_1LD1LE_1LG1RB_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_096_24 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LF_1LA1RD_1LD1LE_1RG1RB_0LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.
