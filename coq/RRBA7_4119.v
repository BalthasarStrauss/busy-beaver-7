(* RRBA7_4119.v — 5 machine-checked BB(7) RRBA proofs (shard 4119) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4119_00 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LC1LA_0RB0RE_1LA1RF_0RG0LC_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4119_01 : ~halts (TM_from_str "1RB0LB_0LC0RE_0LF1LD_1LA0RC_1LB0RD_0RD1LG_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4119_02 : ~halts (TM_from_str "1RB0LB_1LC0LB_0LD0LD_1RE0LG_1RF---_1LA0RG_0RC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4119_03 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RE0LD_1LC1LB_1RG0RA_0RE0RC_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4119_04 : ~halts (TM_from_str "1RB0LC_0LA1LC_0RD0LF_1RE0RG_1LC0RE_1RG0LB_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
