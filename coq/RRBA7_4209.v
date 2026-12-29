(* RRBA7_4209.v — 5 machine-checked BB(7) RRBA proofs (shard 4209) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4209_00 : ~halts (TM_from_str "1RB0LF_1LC---_0LA1RD_0RB0RE_1LF1RG_0LD0RB_0RC1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4209_01 : ~halts (TM_from_str "1RB0LF_1LC0LC_0LA1LD_1RE0LC_1RF0RE_1LB1LG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4209_02 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RC_1LE1LD_0LF0RD_1LA0LG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4209_03 : ~halts (TM_from_str "1RB0LF_1RC1RB_1RD0RG_0LE---_1LA0LF_1RF1LE_0RB1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4209_04 : ~halts (TM_from_str "1RB0LG_0LC0RB_0LD0RC_1LA1RE_0LE0RF_1RD1LB_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
