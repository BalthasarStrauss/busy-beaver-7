(* RRBA7_3677.v — 5 machine-checked BB(7) RRBA proofs (shard 3677) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3677_00 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LD0LF_0LA1RE_1LD0RF_0RG0RA_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3677_01 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA1RD_0RE---_1RC1RB_1LG1LA_0RF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3677_02 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA0RD_0LC---_1LF1RC_0LE0RG_0RB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3677_03 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RE0RD_1RC0RB_1LA1RF_0RG0LA_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3677_04 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD0LC_1RA0LF_---1RB_0LG0LA_0LA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
