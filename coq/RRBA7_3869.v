(* RRBA7_3869.v — 5 machine-checked BB(7) RRBA proofs (shard 3869) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3869_00 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LC_0RE1RA_0LB1RF_0RG---_0RE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3869_01 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA0LD_1RE1LC_0RC0RG_0RB0RE_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3869_02 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0RF_1LE0LG_1LF0LD_1RG1RA_1LD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3869_03 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LD0RG_1LE0RC_1LA0RF_---1LC_0RB1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3869_04 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD1RB_1LA0RG_1LF1LA_1RB1RA_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
