(* RRBA7_3778.v — 5 machine-checked BB(7) RRBA proofs (shard 3778) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3778_00 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD1RF_1RA1LD_0RA1LE_0RG0LA_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3778_01 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA0RD_1RE---_1RC1RE_1LE0LG_0RB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3778_02 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RD1LC_1RA0LE_0RD1LE_0RG0LD_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3778_03 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LD0LC_1RE0RB_1RA1RF_1LB---_0LA1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3778_04 : ~halts (TM_from_str "1RB0RG_1RC0RF_0RD0RA_0LE---_1LF1LF_0LA1LA_1LD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
