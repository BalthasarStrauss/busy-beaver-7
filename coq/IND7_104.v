(* IND7_104.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 104) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_104_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1RC_---0LE_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_01 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1RC_0LE0RC_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1RC_0LE0RD_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1RC_0RA0LE_1LA1RE_1LE1LF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RD1RC_0LD0LE_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_05 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RD1RC_0LD1LE_1LA0LF_1LC1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RC0RD_0LE1LC_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_07 : ~halts (TM_from_str "1RB0LF_1LC1LB_0LA0RD_1RE1RD_1RC1LE_0LB0LG_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_08 : ~halts (TM_from_str "1RB0LF_1LC1LB_0LG0RD_1RE1RD_0LA0LG_---1LA_1RG0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_09 : ~halts (TM_from_str "1RB0LF_1LC1LB_1LG0RD_1RE1RD_0LA1LG_---1LA_1RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_10 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RD1RC_1RE1LD_0LA0RC_---0LG_1RA1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_11 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0RD_1RE1RD_0LA1LG_---1LA_1RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_12 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RG0RD_1RE1RD_0LA1LG_---1LA_1RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_13 : ~halts (TM_from_str "1RB0LF_1LC1LC_1RE1RD_---0RC_0LA1RE_1LG1LF_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_14 : ~halts (TM_from_str "1RB0LF_1RC0RC_0LD0LG_---0LE_1LA1RE_1LE1LF_0RA1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_15 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD0RD_0LE1LA_---1LA_1LG1LF_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_16 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD0RE_0LE1LA_---1LA_1LG1LF_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_17 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD0RE_0LE1RD_---1LA_1LG1LF_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_18 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD1LC_0LC1RE_1RD1RA_0LG1LA_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_19 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD1RA_0LE1RC_1RD1LE_0LG1LA_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_20 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB---_1RE1RB_0LA1RE_1LG1LF_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_21 : ~halts (TM_from_str "1RB0LF_1RC0RD_0RD---_0RE1RB_0LF0LG_1LG1LF_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_22 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD---_0RE1RB_0LF0LG_1LG1LF_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_23 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD0LC_1LA1LE_0RG1LD_1RF1RC_0RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_104_24 : ~halts (TM_from_str "1RB0LF_1RC0RE_1RD1LC_0LC1RE_1RD1RA_0LG1LA_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.
