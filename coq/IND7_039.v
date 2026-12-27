(* IND7_039.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 39) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_039_00 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD0LG_0LE---_1LF1LE_0RB1LC_1RB0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_01 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD0RD_1LE1RD_---0LF_1LG1LF_0RA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_02 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1LC_1LE1LF_0RB0LC_---0RG_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_03 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1RC_0LC0LE_1LF1LE_0RA1LG_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_04 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1RC_1LD0LE_1LF1LE_0RA1LG_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_05 : ~halts (TM_from_str "1RB1RA_0RC0RB_0RD0LF_1RE0RA_1LC0LG_1LF1LE_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_06 : ~halts (TM_from_str "1RB1RA_0RC0RB_0RD0RF_1LD0LE_1LB0LC_1RG---_1RD0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_07 : ~halts (TM_from_str "1RB1RA_0RC0RB_1LD0LE_0RE0LG_---0RF_1RC1RA_1LG1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_08 : ~halts (TM_from_str "1RB1RA_0RC0RB_1LD1LC_0LE0LG_1LE1LF_1RG1LB_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_09 : ~halts (TM_from_str "1RB1RA_0RC0RE_0LD0RF_1LB1LD_1LC1LA_---1RG_0RA0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_10 : ~halts (TM_from_str "1RB1RA_0RC0RE_0RD1LA_1RE1RC_1LF---_0LB0LG_1RE1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_11 : ~halts (TM_from_str "1RB1RA_0RC0RE_0RD1RA_1RE1RC_1LF---_0LB0LG_1RE1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_12 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LC1LD_0RA1RE_0RF0RE_1LF0LC_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_13 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0LA_0LE---_0LF1LE_0RF1RB_1RA1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_14 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RA_0RE---_0RF0LG_0LG1RC_1LG1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_15 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RA_0RE---_0RF0LG_1LD1RC_1LG1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_16 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RA_0RE1LG_0RF1RC_1LF1LD_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_17 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RG_0RE1LF_1RC1LC_1LF0RE_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_18 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RG_0RE1LF_1RC1LD_1RE0LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_19 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RG_0RE1LF_1RC1RA_1RG0LD_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_20 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_0LE---_0RF0LG_0LG1RC_1LG1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_21 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_0LE---_0RF0LG_1RD1RC_1LG1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_22 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_0LE---_1LE1LF_0RG0LE_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_23 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_0LE---_1LE1LF_0RG0LE_1RC0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_039_24 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_0LE---_1LF1RC_1LF1LG_0RE0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.
