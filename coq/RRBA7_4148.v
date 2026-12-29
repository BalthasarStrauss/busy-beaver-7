(* RRBA7_4148.v — 5 machine-checked BB(7) RRBA proofs (shard 4148) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4148_00 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RA_0RC0LE_1LB1LF_0LG0LE_1RD1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4148_01 : ~halts (TM_from_str "1RB0LA_0LC1LF_1LE1RD_0RC0RD_1LA---_1RE1RG_1RA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4148_02 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1RF_1RF0RG_1RC1LE_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4148_03 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD0RF_1LE0LB_0LA1RF_0RG1RB_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4148_04 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD0RE_1LA0RF_0RC1RD_1RG0LD_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
