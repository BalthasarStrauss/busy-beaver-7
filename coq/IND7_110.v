(* IND7_110.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 110) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_110_00 : ~halts (TM_from_str "1RB0RC_0RC---_0LD1RF_0LE0LD_0LF1LE_0LG1RG_1RA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_01 : ~halts (TM_from_str "1RB0RC_0RC---_1RD1RA_0LE1RD_1RA0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_02 : ~halts (TM_from_str "1RB0RC_1LA0LC_1RF0LD_1LE1LD_1LC1RE_0RB0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_03 : ~halts (TM_from_str "1RB0RC_1LA0LC_1RF0LD_1LE1LD_1LC1RE_0RB1RG_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_04 : ~halts (TM_from_str "1RB0RC_1LA0LD_0RE1LB_1RA1LD_0RF1RE_1LA1RG_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_05 : ~halts (TM_from_str "1RB0RC_1LA0LD_0RE1LB_1RA1LD_0RF1RE_1RA1RG_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_06 : ~halts (TM_from_str "1RB0RC_1LA0LD_0RE1LB_1RA1LD_1RF1RE_0LD0RG_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_07 : ~halts (TM_from_str "1RB0RC_1LA0LD_0RF1LB_1RE1LD_0RG0RC_0RB1RF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_08 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RF1LD_1LA1RG_1RA1LE_0RD1RF_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_09 : ~halts (TM_from_str "1RB0RC_1LA0RD_0LD1LB_1RE1RD_0LF0RG_0LA1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_10 : ~halts (TM_from_str "1RB0RC_1LA0RD_0LG1LB_0RE1RD_1LF0LC_1RA---_1LE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_11 : ~halts (TM_from_str "1RB0RC_1LC---_1RD1RA_0LE1RD_1RA0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_12 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RD1RC_0LE1LG_---0LF_1RA1LE_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_13 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RE0LD_1LB1LD_0RG1RF_---0LA_0LB0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_14 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RE0LD_1LB1LD_0RG1RF_---0LA_0LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_15 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RG1RD_1LB1LE_1RA1LF_0LD0LE_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_16 : ~halts (TM_from_str "1RB0RC_1RC0LC_0LD1RA_---0LE_1RA0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_17 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD1RC_0LB1RG_1LG1LF_---1LB_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_18 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD0LF_---1LB_0RG0LB_1RB1LF_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_19 : ~halts (TM_from_str "1RB0RC_1RC1LB_1RD1RC_0LE1LD_1RG0LF_1LA1LE_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_20 : ~halts (TM_from_str "1RB0RC_1RC1LE_1RD1RC_0LE1LG_0LG0LF_---1LB_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_21 : ~halts (TM_from_str "1RB0RC_1RC1RB_0LD1RA_---0LE_1RA0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_22 : ~halts (TM_from_str "1RB0RD_0LC0LD_1LD1RC_1RF0LE_1LC1LE_0RB1RG_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_23 : ~halts (TM_from_str "1RB0RD_0LC1LC_1RA1LB_1RE1RD_1LF1RG_1LE0LB_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_110_24 : ~halts (TM_from_str "1RB0RD_0LC1RD_1RB1LC_1RB1RE_1RA0LF_0LG1LE_1LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.
