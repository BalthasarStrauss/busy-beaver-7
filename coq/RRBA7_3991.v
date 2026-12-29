(* RRBA7_3991.v — 5 machine-checked BB(7) RRBA proofs (shard 3991) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3991_00 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RD1LA_0LA1LG_1RF---_0LD1LF_0LF0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3991_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0RA0LB_1RD1RG_0LE0LB_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3991_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0RA0LB_1RD1RG_0LE1RA_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3991_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0RA1LB_1RD0RG_1LE1RA_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3991_04 : ~halts (TM_from_str "1RB0RE_1RC0LA_1LD1RD_1RF1RA_0LF---_1LB0RG_1LE1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
