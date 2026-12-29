(* RRBA7_3899.v — 5 machine-checked BB(7) RRBA proofs (shard 3899) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3899_00 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RA_1RE1RE_0LA0LF_1RA1LE_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3899_01 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LF0LD_1LA---_1RF0RA_1LG1LF_1RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3899_02 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LE1LD_1LA0RD_0RA1LF_0LG---_0LE0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3899_03 : ~halts (TM_from_str "1RB1LB_1RC0LA_0LD1RE_1RF0RE_1LC1RD_0LA0RG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3899_04 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0RB_1RA0LC_1RF---_0RG0RA_1LC1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
