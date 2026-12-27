(* IND7_145.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 145) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_145_00 : ~halts (TM_from_str "1RB1RB_0LC1RB_1RF0LD_1LE1LD_1LC1RE_1LA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_01 : ~halts (TM_from_str "1RB1RB_0RC1RG_0LD0LA_1LE1RD_1LA0LF_1LD1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_02 : ~halts (TM_from_str "1RB1RB_1LA0LC_1RF0LD_1LE1LD_1LC1RE_0RB0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_03 : ~halts (TM_from_str "1RB1RB_1LA0LC_1RF0LD_1LE1LD_1LC1RE_0RB1RG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_04 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0RA_0LE0LA_1LF1RE_1RC0LG_1LE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_05 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0RA_0LE0LF_1LF1RE_1RC0LG_1LE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_06 : ~halts (TM_from_str "1RB1RC_0LA1LB_0RD0LF_1LE0RG_1LA0LC_---1LE_0RE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_07 : ~halts (TM_from_str "1RB1RC_0LC1LF_1RA0LD_1LC1LE_0LG0RC_1RE0LB_0LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_08 : ~halts (TM_from_str "1RB1RC_0LC1LF_1RA0LD_1LC1LE_0LG0RC_1RE0LB_1LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_09 : ~halts (TM_from_str "1RB1RC_0LC1LF_1RA0LD_1LC1LE_0LG0RC_1RE0LB_1RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_10 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RA_0LE1RD_1RC0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_11 : ~halts (TM_from_str "1RB1RC_1LA0LA_0LD1LC_0LE1LB_1RF---_0RF0RG_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_12 : ~halts (TM_from_str "1RB1RC_1LA0LD_0LD1LC_0LE1LB_1RF---_0RF0RG_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_13 : ~halts (TM_from_str "1RB1RC_1LA0LE_---0RD_0RB1RA_0LA0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_14 : ~halts (TM_from_str "1RB1RC_1LA0RC_0LD1LC_0LE1LB_1RF---_0RF0RG_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_15 : ~halts (TM_from_str "1RB1RC_1LC---_0RD0RA_0LE0LF_1LF1RE_1RC0LG_1LE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_16 : ~halts (TM_from_str "1RB1RC_1LC---_1RF0LD_0LE1LG_1LB1LC_0LA0RA_1LF1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_17 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RE1LD_1RA0LD_1RB0RF_0RG---_1RG0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_18 : ~halts (TM_from_str "1RB1RC_1LC0LC_1RE0LD_1LB1LF_0LA0RA_1LE0LG_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_19 : ~halts (TM_from_str "1RB1RC_1LC0LC_1RE0LD_1LB1LF_0LA0RA_1LE1LG_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_20 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RA_0LE0LB_1LF1RE_1RA0LG_1LE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_21 : ~halts (TM_from_str "1RB1RD_0LC1LD_1LF1LD_1RA1RE_1RG0LF_1LE1LB_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_22 : ~halts (TM_from_str "1RB1RD_0LC1RA_0LE1RD_0RB0LF_1RA1LE_1LB1LG_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_23 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_1RF0LE_0LF1LD_1LG0RA_0LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_145_24 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_1RF0LE_0LF1LD_1LG0RA_0LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.
