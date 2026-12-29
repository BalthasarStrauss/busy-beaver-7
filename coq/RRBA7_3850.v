(* RRBA7_3850.v — 5 machine-checked BB(7) RRBA proofs (shard 3850) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3850_00 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD0RA_1LE1LE_0LA0LF_1RA1RC_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3850_01 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0LA_1RE1RA_---1RF_1LD0RB_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3850_02 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LA0RA_0RG0LE_1RE1LF_1LD1LA_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3850_03 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LD1LC_1LA0LG_1RB0RF_1LB---_1LB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3850_04 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA0LE_1LA0RF_1RB1LC_0RC0RG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
