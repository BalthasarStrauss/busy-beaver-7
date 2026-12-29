(* RRBA7_3668.v — 5 machine-checked BB(7) RRBA proofs (shard 3668) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3668_00 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1LA0LE_0RA1LF_0LA1LG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k6_n1_l1_10k mir=False *)
Lemma rrba_3668_01 : ~halts (TM_from_str "1RB0LD_1LC0LA_1LD1LA_1RE1LB_1RF0RE_1LG---_0RB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (0%nat, 16%nat) 1%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3668_02 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD1RF_0RE0LF_1LA---_1RG0LC_1LB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3668_03 : ~halts (TM_from_str "1RB0RA_1RC0RD_0LD1RF_1LE0RD_1LF---_1RA0LG_0LB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3668_04 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0LE_1LC0RG_0LF---_1LB1RD_1RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
