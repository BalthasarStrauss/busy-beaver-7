(* RRBA7_3751.v — 5 machine-checked BB(7) RRBA proofs (shard 3751) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3751_00 : ~halts (TM_from_str "1RB0LG_0LC---_1RD1LC_1RG1RE_1RF0RD_1LA1RF_1RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3751_01 : ~halts (TM_from_str "1RB0LA_1RC0LA_0LD---_1RE1LD_1RA1RF_1LG0RE_1LB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3751_02 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1LA1LE_0RA1LF_0LA0LG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3751_03 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1RB0LA_0RD0LF_1RG0LG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3751_04 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LE1LA_0RG0RB_1LC0RF_0RB---_0LA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
