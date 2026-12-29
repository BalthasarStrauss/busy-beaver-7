(* RRBA7_3922.v — 5 machine-checked BB(7) RRBA proofs (shard 3922) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3922_00 : ~halts (TM_from_str "1RB---_1LC0RE_0RD0LC_1LE1RB_0LF0RE_1RC1LG_1LE0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3922_01 : ~halts (TM_from_str "1RB---_1RC1RD_1LB1RC_0RF1LE_0LD0LE_1RG0RA_0RB1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3922_02 : ~halts (TM_from_str "1RB0LA_0RC1LE_1LD0RB_1LA1RE_0RD0RF_1RG0LD_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3922_03 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1RA_0RF---_1LG0RB_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3922_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LG_1LE0RF_1RG1LC_---1RB_0RF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
