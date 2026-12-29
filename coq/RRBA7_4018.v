(* RRBA7_4018.v — 5 machine-checked BB(7) RRBA proofs (shard 4018) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4018_00 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LF1LD_1RA0LC_0RA1RG_0LE0LE_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4018_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RD0LD_1RE0LF_1RA1RG_0LC1RB_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4018_02 : ~halts (TM_from_str "1RB1RB_0LC---_1RA0RD_1RE0LF_1LF0RG_0LG0LE_0RC1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4018_03 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RG_1LE1RA_1LF0LE_0RC1LD_1RF1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4018_04 : ~halts (TM_from_str "1RB1RC_0LC0RA_1RB1LD_1LE0LF_1LC0RG_1LE---_0LE1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
