(* RRBA7_3909.v — 5 machine-checked BB(7) RRBA proofs (shard 3909) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3909_00 : ~halts (TM_from_str "1RB0LA_1LC1RF_0RE1LD_0LB0RA_1RA0RF_1RE0LG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3909_01 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RE_1LA1LC_1RF1RB_0RG0LD_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3909_02 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RA_1RE0LD_0RF1RC_1LG0RE_0LG1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3909_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LA0LD_1LE1RD_1RD1LA_1RB1RG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3909_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LA0LD_1LE0RF_1RD1LA_0LE---_1RB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
