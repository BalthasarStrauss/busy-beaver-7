(* IND7_033.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 33) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_033_00 : ~halts (TM_from_str "1RB1LD_0LC0RF_0LD1LC_0RE0LG_1RF1RE_1LB1LA_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_01 : ~halts (TM_from_str "1RB1LD_0RC0RE_0RD1RA_1RE1RC_1LF---_0LB0LG_1RE1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_02 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD1RC_1LE1RD_1RA0LF_0RA1LF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_03 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD1RC_1LE1RD_1RD0LF_0RA1LF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_04 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD1RF_1LB1RE_0RA0RD_1LG1RC_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_05 : ~halts (TM_from_str "1RB1LD_0RC1RG_1RD0LA_1LE1LD_0RG1RF_1LC1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_06 : ~halts (TM_from_str "1RB1LD_1LB0LC_1LD0LG_0RE1LD_1RA0RF_1RE1RF_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_07 : ~halts (TM_from_str "1RB1LD_1LC0LA_0RE0RD_---1LB_0LA0RF_1RG1RF_1RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_08 : ~halts (TM_from_str "1RB1LD_1LC0RF_---0LD_1LE1LC_0RB0RA_1RG1RF_1RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_09 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RD1RC_1LE1LD_1RF0LA_---0RB_1RF1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LD0RF_1LE0LA_0RC0RA_---1RG_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LD0RF_1LE0LA_0RC0RA_0LG1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LD0RF_1LE0LA_0RC1LE_---1RG_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LD0RF_1LE0LA_0RC1LE_0LG1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LD0RF_1RE0LA_0RC1LE_---1RG_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LD0RF_1RE0LA_0RC1LE_0LG1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LD0RG_1LF0LE_---1LD_0RC0RA_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_17 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RE_0RG1RC_1RF1RE_0RC1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_18 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RE_1LD1RC_1RF1RE_0RC1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_19 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RF_1RA1LD_0RB0LA_1RC1RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_20 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD1RC_1RE0LF_1LD1RE_0RA1LF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_21 : ~halts (TM_from_str "1RB1LE_0RC1LB_0LD0RG_0RE1LF_1RC1RG_1LF0LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_22 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LB1LA_1LE1RD_1LG0RF_1RC0RE_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_23 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LC1LA_0RB1RD_0LF0RE_1LG0RA_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_033_24 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LC1LA_0RB1RD_0LF0RE_1LG0RA_0LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.
