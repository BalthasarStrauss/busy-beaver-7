(* RRBA7_3915.v — 5 machine-checked BB(7) RRBA proofs (shard 3915) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3915_00 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD1RF_1LA0RB_0RA0LA_0RD0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3915_01 : ~halts (TM_from_str "1RB1LA_1LC1LD_1RD0LB_0RF1RE_0RA0RC_1RG1RB_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3915_02 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LE1LD_1LA1LG_0RA1LF_0LG---_0LE0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3915_03 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LA_1RE0LA_1RC1RF_0RG0RB_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3915_04 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0LE_0LA1LA_1RA0LG_---0RA_0LB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
