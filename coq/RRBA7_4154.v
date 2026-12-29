(* RRBA7_4154.v — 5 machine-checked BB(7) RRBA proofs (shard 4154) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4154_00 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LA0RA_1RA0LB_1RG0LF_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4154_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RE_1LA---_1LA0LG_0RB1RD_1LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4154_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_1LA1LA_1LA0LD_0RB1RD_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4154_03 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RE0LD_1RC0RF_0RG1RA_0LG---_0LA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4154_04 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RE_1RC1LD_1RF1LC_1RA0RG_0RC0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
