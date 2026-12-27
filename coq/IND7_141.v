(* IND7_141.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 141) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_141_00 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_0LE1LF_0RF---_1LA1LC_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_01 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_0LE1LF_0RF0RA_1LA1LC_0RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_02 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_0RE1LE_0LF1LC_1LA0RA_0RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_03 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_0RE1LE_1LF1LC_1LB---_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_04 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_0RE1LE_1LF1LC_1RB---_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_05 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_0RE1LF_0LF0RA_1LA1LC_0RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_06 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_1LE1LC_0LF---_1RA0RD_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_07 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_1LE1LC_0LF---_1RA1LF_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_08 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_1LE1LC_0LF0RA_1RA0RD_0RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_09 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_1LE1LC_0LF0RA_1RA1LF_0RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_10 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_1LE1LC_1LF---_1LB1LF_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_11 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_1LE1LC_1LF---_1RB1LF_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_12 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_1LE1LC_1LF0RA_1LB1LF_0RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_13 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_1LE1LC_1LF0RA_1RB1LF_0RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_14 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_1LE1LC_1RF---_1LB1LF_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_15 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_1LE1LC_1RF---_1RB1LF_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_16 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_1LE1LC_1RF0RA_0LE1LF_0RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_17 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_1LE1LC_1RF0RA_1LB1LF_0RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_18 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RG0LD_1LE1LC_1RF0RA_1RB1LF_0RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_19 : ~halts (TM_from_str "1RB1RA_0LC1LD_---0LD_0RE1LE_1RF0LG_1LA0RC_1LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_20 : ~halts (TM_from_str "1RB1RA_0LC1LD_---0LD_0RE1LE_1RF0LG_1RA0RC_1LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_21 : ~halts (TM_from_str "1RB1RA_0LC1LD_1LC0LD_1LE0RB_0LF0LG_1RG---_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_22 : ~halts (TM_from_str "1RB1RA_0LC1LF_---0LD_1LE1LC_0LF1LE_1RG1LF_0LA0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_23 : ~halts (TM_from_str "1RB1RA_0LC1LF_---0LD_1LE1LC_0LF1LE_1RG1LF_1LB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_141_24 : ~halts (TM_from_str "1RB1RA_0LC1LF_---0LD_1LE1LC_0LF1LE_1RG1LF_1LF0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
