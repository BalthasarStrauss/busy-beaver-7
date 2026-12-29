(* RRBA7_4027.v — 5 machine-checked BB(7) RRBA proofs (shard 4027) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4027_00 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF0RD_---1RE_1LA0RG_0LE0LG_0LA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4027_01 : ~halts (TM_from_str "1RB0LC_1LC1LF_1RE0LD_0RE0LB_1LA0RG_0RC0RD_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4027_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1RD_0LA---_1RF0RA_0RG1LB_0LA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4027_03 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RF_1LA0LF_0RB1RD_1LA0RG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4027_04 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1RD_0RE0LD_1LF0RB_0LA1RG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
