(* RRBA7_4151.v — 5 machine-checked BB(7) RRBA proofs (shard 4151) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4151_00 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1LE_1LC---_0LF0LA_0LG1RA_0RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4151_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_0LB0LE_0LF1LA_0RA1LG_0RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4151_02 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LB_1RC1LF_1LB0LE_0LE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4151_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0RD_1RE1LA_0RC0RF_0RD1RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4151_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1RD_0LA0LE_0RF---_1LG0RA_1RG0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
