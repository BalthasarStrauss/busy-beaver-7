(* RRBA7_3782.v — 5 machine-checked BB(7) RRBA proofs (shard 3782) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3782_00 : ~halts (TM_from_str "1RB0RA_0RC1RG_1RD0LF_0LE---_1RA0LF_1LE1LB_0RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3782_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_1RE1LE_1LB0RF_0LD0RG_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3782_02 : ~halts (TM_from_str "1RB0RD_1LC---_0RA1RD_1RC0LE_0RA1LF_0LG0LA_1LE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3782_03 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RE1LD_0LE0LG_0RA---_1LG1RA_0LA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3782_04 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_0RE1RA_0LF1LC_1LE0RG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
