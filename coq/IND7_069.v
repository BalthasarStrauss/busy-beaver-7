(* IND7_069.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 69) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_069_00 : ~halts (TM_from_str "1RB1RF_0LC1RA_0RC1LD_0RB1LE_0LD0LF_0RA1LG_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_01 : ~halts (TM_from_str "1RB1RF_0LC1RA_0RD1LD_0RB1LE_0LD0LF_0RA1LG_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_02 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0LA_1LE1LD_0RF1RE_1LG0RA_0LG0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_03 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1LC_0LE1RD_0RF0LC_0RG0RA_1RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_04 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RC_1LE1LD_0RF1RE_1LG0RA_0LG0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_05 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD0LA_1LE1LD_0RF1RE_1LG0RA_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_06 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RC_1LE1LD_0RF1RE_1LG0RA_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_07 : ~halts (TM_from_str "1RB1RF_0RC0RB_0LD---_1LD1LE_0RF0RE_1LG1RA_0LC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_08 : ~halts (TM_from_str "1RB1RF_0RC0RB_0LD---_1LD1LE_0RF0RE_1LG1RA_0LC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_09 : ~halts (TM_from_str "1RB1RF_0RC0RG_0LD1LE_1LC---_0RA1LE_0RB0RF_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_10 : ~halts (TM_from_str "1RB1RF_0RC0RG_0LD1RE_1LC---_0RA1LE_0RB0RF_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_11 : ~halts (TM_from_str "1RB1RF_0RC1LB_1LA0RD_1RE1RD_1RC1LE_1LG0LA_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_12 : ~halts (TM_from_str "1RB1RF_0RC1LB_1LD0LB_1LE0LG_0RF1RE_1RC0RA_0LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_13 : ~halts (TM_from_str "1RB1RF_0RC1LE_0RD1RG_1LA1RC_1LB1LF_0LB0RA_---1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_14 : ~halts (TM_from_str "1RB1RF_0RC1LG_1LD1LE_0LC---_0RA1LE_0RB0RF_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_15 : ~halts (TM_from_str "1RB1RF_1LB1LC_0RD0RC_1LF1RE_---1RA_0LG0RE_0LB1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_16 : ~halts (TM_from_str "1RB1RF_1LC---_0LB1LD_0RE1LD_1LE1RA_0RG0RF_0RB0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_17 : ~halts (TM_from_str "1RB1RF_1LC---_0LB1LD_0RE1LD_1LE1RA_0RG0RF_0RB1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_18 : ~halts (TM_from_str "1RB1RF_1LC---_0LB1RD_0RE1LD_1LE1RA_0RG0RF_0RB0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_19 : ~halts (TM_from_str "1RB1RF_1LC---_0LB1RD_0RE1LD_1LE1RA_0RG0RF_0RB1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_20 : ~halts (TM_from_str "1RB1RF_1LC0LD_0RB1RC_1LE1LD_0RF1RE_1LG0RA_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_21 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LD1RC_---1LB_1LF1LE_0RG0RC_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_22 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LE1RD_0RF0RB_1LD1LE_---0RG_1RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_23 : ~halts (TM_from_str "1RB1RF_1LC0LG_0RE0LD_1LB1LD_1LD0RF_---0RG_1LE1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_069_24 : ~halts (TM_from_str "1RB1RF_1LC0LG_0RE0LD_1LB1LD_1RD0RF_---0RG_1LE1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
