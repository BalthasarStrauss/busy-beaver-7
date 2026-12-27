(* IND7_140.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 140) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_140_00 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF---_1LB0RA_1LF1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_01 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF---_1RA0RA_0LF1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_02 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF---_1RB0RA_1LF1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_03 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF---_1RG0RA_0LE1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_04 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF1LC_---0RA_0LD0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_05 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF1LC_---0RA_0RE0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_06 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF1LC_---0RA_1LA0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_07 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF1LC_---0RA_1RE0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_08 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF1LD_---0RA_0LD0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_09 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_0RE1LG_1LA---_0RF0RA_0LE1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_10 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE1LC_1LA---_0LD0RG_0RF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_11 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE1LC_1LA---_0LD0RG_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_12 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE1LC_1LA---_0RG0RF_0RA0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_13 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE1LC_1LA---_1RD0RG_0RF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_14 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE1LC_1LA---_1RD0RG_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_15 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE1LC_1LA0RA_1LD0RG_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_16 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE1LG_1LB---_0RF0RA_1LA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_17 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE1LG_1LB---_0RF0RA_1LE1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_18 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE1LG_1LB0RA_0RE---_1LA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_19 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE1LG_1LB0RA_0RE---_1LE1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_20 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE1LG_1RB---_0RF0RA_1LA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_21 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE1LG_1RB---_0RF0RA_1LE1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_22 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE1LG_1RB0RA_0RE---_1LA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_23 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE1LG_1RB0RA_0RE---_1LE1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_140_24 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1RE1LG_1LB---_0RF0RA_1LE1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.
