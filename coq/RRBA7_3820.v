(* RRBA7_3820.v — 5 machine-checked BB(7) RRBA proofs (shard 3820) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3820_00 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0RE_0RF0LE_0LA0LD_1RA0LE_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3820_01 : ~halts (TM_from_str "1RB0RE_0LC1RA_1LF0LD_1RE1LC_0RC0RG_1RB0LD_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3820_02 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LG1LD_1RB0LF_1LF1RA_0LA0RB_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3820_03 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RE0LD_1LE0LB_1RA0RC_0LA0LG_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3820_04 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LD0LC_1RA0LF_1RB1RG_1LC0RD_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
