(* RRBA7_3800.v — 5 machine-checked BB(7) RRBA proofs (shard 3800) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3800_00 : ~halts (TM_from_str "1RB0LE_0RC1RE_0LD1RF_1LE1RA_1RD0LA_0RG---_0RC0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3800_01 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RD_1RE0RG_1LA0LF_1LE0LG_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3800_02 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RD1LD_1RB0LF_1LF1RA_0LA0LG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3800_03 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LB_0RA1RB_1RA---_0RG0LD_0LB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3800_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_1LA1LA_0RB0RA_0LA1LG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
