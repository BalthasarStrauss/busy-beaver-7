(* RRBA7_4195.v — 5 machine-checked BB(7) RRBA proofs (shard 4195) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4195_00 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD1RB_1RE0LG_1LF0LD_---1LG_0RA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4195_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_1RE1LC_1RF---_1RB1LG_1RD0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4195_02 : ~halts (TM_from_str "1RB1RA_1LC0RB_1RG0LD_0LE1LD_0LF0RB_0LB---_1LA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4195_03 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RD1LB_1LA0RE_---1RF_1LB0RD_0RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4195_04 : ~halts (TM_from_str "1RB1RB_1LC0LG_1RD0RD_1RE1RC_1RF---_1LB0RA_1LF0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
