(* RRBA7_3771.v — 5 machine-checked BB(7) RRBA proofs (shard 3771) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3771_00 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_0RE0RB_1LF0LG_1RA1RG_1RD1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3771_01 : ~halts (TM_from_str "1RB1RE_1LC1RC_1RD0LC_0RE1RA_0LB1RF_0RG---_1LE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3771_02 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0LE_0RB0LC_1RF0LD_0RG1RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3771_03 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LD_1RE0LD_0LF0RG_1RA0RB_0LE1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3771_04 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0LG_0RF---_0RB0LE_1RD1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
