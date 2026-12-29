(* RRBA7_4162.v — 5 machine-checked BB(7) RRBA proofs (shard 4162) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4162_00 : ~halts (TM_from_str "1RB1LC_0RC1LE_1RD0LA_1LB0RF_1LC1LG_1LD0LB_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4162_01 : ~halts (TM_from_str "1RB1LC_1LA0LA_1LD0LB_0LE0RF_1LF---_0RG1RF_1LB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4162_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD---_0RF0LE_0LG1LD_1RD1LA_0RA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4162_03 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD1RG_0RD1LA_1RA0RF_0RC0RB_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4162_04 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LA1RD_---0LA_1RC1RF_0RC0RG_1RF0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
