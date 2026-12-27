(* IND7_015.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 15) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_015_00 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RC_0LE1RG_---0LF_0LG1LF_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_01 : ~halts (TM_from_str "1RB0RD_0RC1LF_0RD1RC_1RE0RC_0LB0LA_0LG---_1LG1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_02 : ~halts (TM_from_str "1RB0RD_0RC1LG_1LC1RA_1RE1RD_0RF1LE_1LA0RD_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_03 : ~halts (TM_from_str "1RB0RD_0RC1RB_1RD1LD_1LE0RA_---0LF_1LG1LF_1RB0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_04 : ~halts (TM_from_str "1RB0RD_1LB0LC_0LD0LG_0RE1RD_0RF0RE_1RA---_0RB0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_05 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD0LG_1RE1RA_0RA1LF_1RA0RF_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_06 : ~halts (TM_from_str "1RB0RD_1LC---_1LC1LD_0RE1RG_1LF1RE_0LB0RA_0LE0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_07 : ~halts (TM_from_str "1RB0RD_1LC---_1LF0LD_0RE1RF_1RA1RE_1RC0LG_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_08 : ~halts (TM_from_str "1RB0RD_1LC0LA_1LE1RD_1RG0RB_---0LF_1LA1LF_1RB0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_09 : ~halts (TM_from_str "1RB0RD_1LC0LA_1LE1RD_1RG0RB_---0LF_1LA1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_10 : ~halts (TM_from_str "1RB0RD_1LC0LG_0RA1LC_1RE1LD_1LB0RF_1RD1RF_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_11 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD0LB_---0LE_0RF1LE_1RG1LB_0RE1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_12 : ~halts (TM_from_str "1RB0RD_1RC1LG_1LA0LE_1LC1RD_0LF1RB_0LB1LF_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_13 : ~halts (TM_from_str "1RB0RE_0LC---_1LC1LD_1RA1LF_1RD1RE_1LA1RG_1LB0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_14 : ~halts (TM_from_str "1RB0RE_0RC0LC_1RD1LG_1LD0LE_0RF1RA_0RG---_1LB0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_15 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD1LC_0RA0LG_1LF1RA_1LB---_0RA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_16 : ~halts (TM_from_str "1RB0RE_0RC1LB_1LC1RD_1LG1RA_0RF0RE_0RD0LB_0LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_17 : ~halts (TM_from_str "1RB0RE_0RC1LB_1LC1RD_1LG1RA_0RF0RE_0RD1LC_0LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_18 : ~halts (TM_from_str "1RB0RE_0RC1LB_1LD1RA_0LC---_0RF0RE_0LB0RG_1LG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_19 : ~halts (TM_from_str "1RB0RE_0RC1LB_1LD1RA_0LC---_0RF0RE_0RD0RG_1LG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_20 : ~halts (TM_from_str "1RB0RE_0RC1LB_1LD1RA_0LC---_0RF0RE_1LD0RG_1LG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_21 : ~halts (TM_from_str "1RB0RE_0RC1LB_1LD1RA_0LC1LG_0RF0RE_0RD1RC_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_22 : ~halts (TM_from_str "1RB0RE_0RC1RB_1RD0LA_1LE1LD_0RA0LF_0LD0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_23 : ~halts (TM_from_str "1RB0RE_1LB0LC_0RD1LF_1RA0LA_1RD1RE_1LG0RB_1LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_015_24 : ~halts (TM_from_str "1RB0RE_1LB0LC_0RD1LG_1RA---_0RF1RE_0RD0RF_1LB0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.
