(* RRBA7_3768.v — 5 machine-checked BB(7) RRBA proofs (shard 3768) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3768_00 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RA1RD_1RC1LA_0LC0LA_0RG0RC_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3768_01 : ~halts (TM_from_str "1RB1RD_0RC1RC_1LA0RF_1RF1LE_0LB0LD_0RE0RG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3768_02 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0LF_1RA1RF_1LD0RB_1RB1LC_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3768_03 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD1RG_1RB0RG_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3768_04 : ~halts (TM_from_str "1RB0LA_1LC---_1RD0LC_1RE1RG_0RD0RF_1RA0LA_1LA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
