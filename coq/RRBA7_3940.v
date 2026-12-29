(* RRBA7_3940.v — 5 machine-checked BB(7) RRBA proofs (shard 3940) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3940_00 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1LC_---0LE_1LF1LF_0LA1LD_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3940_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RG_1RE1LD_1LA0LC_0LB1LF_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3940_02 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RE1RD_1LB---_1RG1LA_1LB0RB_0RD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3940_03 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LA_1RE0LC_0RE1LA_1LG0RA_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3940_04 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD---_0RE0LC_1LF1LE_1RA1LG_1RF0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
