(* IND7_058.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 58) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_058_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LE1LF_---1LF_1LG0LD_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_01 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LE1LF_---1LF_1LG0LD_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_02 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LE1LF_---1LF_1LG0LE_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_03 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LE1LF_---1LF_1RG0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LE1LG_---1LF_1RD0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_05 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LE1RD_---1LF_1LG0LD_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_06 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LE1RD_---1LF_1RG0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_07 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0RE---_0LE1LF_1LG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_08 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0RE---_0LE1LF_1RG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_09 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0RE1LD_0LF1RC_1RE0LG_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_10 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LD1RE_1LG0LF_---1LE_0RC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_11 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LD1RE_1RG0LF_---1LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_12 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LE0LF_1LG0LD_---0RC_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_13 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LE0LF_1LG0LD_---0RC_0RC1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_14 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LE0LF_1LG1LD_---1LE_0RC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_15 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LE0LF_1LG1LD_---1LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_16 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LE0LF_1RG0LD_---0RC_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_17 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LE0LF_1RG1LD_---1LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_18 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LE1LE_1LG1LF_---0LD_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_19 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LE1LE_1LG1LF_---0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_20 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LE1LE_1RG1LF_---0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_21 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LE1LF_---1RF_1LG0LD_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_22 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LE1LF_---1RF_1RG0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_23 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LE1LF_1LG0LD_---0RG_0RC1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_058_24 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1RE---_0LF1LF_1LG0LE_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.
