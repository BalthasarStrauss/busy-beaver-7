(* IND7_119.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 119) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_119_00 : ~halts (TM_from_str "1RB0RG_0LC1RB_1LF0LD_1LE1LD_1LC1RE_1LG---_0RA1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_01 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RA0LD_0LE1LE_1LF1LE_1LC1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_02 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RA0LD_0LE1RD_1LF1LE_1LC1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_03 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RA0LD_0RE1LD_1LF1LE_1LC1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_04 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RA0LD_0RE1LE_1LF1LE_1LC1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_05 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RA0LD_1LE1LD_1LF1RA_1LC1RF_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_06 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RA1LD_1RE0LF_1LD1RE_1LC1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_07 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RF0LD_1LE1LD_1LC1RE_---0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_08 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RF0LD_1LE1LD_1LC1RE_---1LG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_09 : ~halts (TM_from_str "1RB0RG_0LC1RC_0LD1RC_1RA0LE_1LF1LE_1LD1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_10 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1RC_0LE0LA_0LA0LF_1LG1LA_1LE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_11 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1RC_0LE1RA_0LA0LF_1LE1LF_0RF0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_12 : ~halts (TM_from_str "1RB0RG_0RC0LG_0LC0LD_1LE1LD_1LF1RE_1RA0LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_13 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD0LA_1LE1RD_1LA0LF_1LD1LF_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_14 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD0LE_1LE1RD_1LA0LF_1LD1LF_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_15 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD0LE_1LE1RD_1LA0LF_1LD1LF_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_16 : ~halts (TM_from_str "1RB0RG_0RC0RC_0LD0LA_1LE1RD_1RA0LF_1LD1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_17 : ~halts (TM_from_str "1RB0RG_0RC0RC_0LD1LA_1LE1RD_1RA0LF_1LD1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_18 : ~halts (TM_from_str "1RB0RG_0RC0RG_0LD0LA_1LE1RD_1RA0LF_1LD1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_19 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD0LA_1LE1RD_1LA0LF_1LD1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_20 : ~halts (TM_from_str "1RB0RG_0RC1RB_0LC0LD_1LE1LD_1LF1RE_1RA0LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_21 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0LC_0LE1LD_1RF1LE_1RA1RB_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_22 : ~halts (TM_from_str "1RB0RG_0RC1RE_0RD1RC_1LA0RF_0LF---_0LA0LG_1LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_23 : ~halts (TM_from_str "1RB0RG_1LB0RC_0LD1LA_1LE1RD_1RA0LF_1LD1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_119_24 : ~halts (TM_from_str "1RB0RG_1LB0RC_0LD1RC_1RA0LE_1LF1LE_1LD1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
