(* RRBA7_3983.v — 5 machine-checked BB(7) RRBA proofs (shard 3983) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3983_00 : ~halts (TM_from_str "1RB1RE_0LC1RE_1RA0LD_1LE1RG_0LF0LB_0LG0RC_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3983_01 : ~halts (TM_from_str "1RB1RE_1LC1LF_0LD0LC_0RE1LG_1LA0RA_---1RA_0LE0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3983_02 : ~halts (TM_from_str "1RB1RE_1RC0RE_1LD0RA_0RE0LE_0RC0LF_1LG---_1RC1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3983_03 : ~halts (TM_from_str "1RB1RF_0LC1RD_1RD1LB_1RE0LE_1RG1RF_0RA0LF_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3983_04 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0RA_0LE---_0LA1LF_0LA1LA_1LG0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
