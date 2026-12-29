(* RRBA7_3886.v — 5 machine-checked BB(7) RRBA proofs (shard 3886) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3886_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LB_0RA0LD_1RA---_0RG0LD_0LB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3886_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RB0LD_1LE0LD_1RF1LC_1RA0RG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3886_02 : ~halts (TM_from_str "1RB0RG_0LB0RC_1RD1RE_1LB1RA_1LF0RA_0LC0LE_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3886_03 : ~halts (TM_from_str "1RB0RG_0LC0RC_0RG1LD_1RE1LG_1RA1RF_1RC---_0LE0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3886_04 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD0RA_0LE---_1RD1LF_0LA1LA_1LD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
