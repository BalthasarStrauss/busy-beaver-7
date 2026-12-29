(* RRBA7_3942.v — 5 machine-checked BB(7) RRBA proofs (shard 3942) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3942_00 : ~halts (TM_from_str "1RB0RD_0LC---_0LD1LD_1RE1RF_1RA1RE_1LF0LG_0LD1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3942_01 : ~halts (TM_from_str "1RB0RE_1LC0RE_0RA1LD_0LC0LF_1LF1RA_0LA0LG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3942_02 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LF0LD_0LE1LA_1RF1RG_1RB0LB_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3942_03 : ~halts (TM_from_str "1RB0RF_0RC1RD_0LD---_0RE1LG_1LF0RB_1LA0LE_0LF1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3942_04 : ~halts (TM_from_str "1RB0RF_0RC1RD_0LD0RF_1LE---_1RA0LB_1RG1LC_0RE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
