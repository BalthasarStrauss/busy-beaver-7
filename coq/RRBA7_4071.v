(* RRBA7_4071.v — 5 machine-checked BB(7) RRBA proofs (shard 4071) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4071_00 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD0LA_1RD1RG_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4071_01 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1LC_0RF1RA_1LG0RB_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4071_02 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RE0LD_1LC1LB_0LG0RA_0RE0RC_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4071_03 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RA_1RE0LA_1RA0LF_0LD1LF_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4071_04 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LG_1LE0LB_1RC1LF_1LB0LE_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
