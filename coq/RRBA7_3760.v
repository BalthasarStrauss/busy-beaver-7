(* RRBA7_3760.v — 5 machine-checked BB(7) RRBA proofs (shard 3760) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3760_00 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA1LD_0RE0LF_1LF1RA_0LA1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3760_01 : ~halts (TM_from_str "1RB1LC_0RC1LA_1RD0LA_1LE0RG_---1LF_1RB0LG_1LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3760_02 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC0RG_1RF0RC_1LE0RD_0LA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3760_03 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0LE_1LC1LA_---1RF_1LG0RF_1LD1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3760_04 : ~halts (TM_from_str "1RB0RA_0RC1RG_0RD0LE_1RE0LA_1LF0RA_0LC1LB_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
