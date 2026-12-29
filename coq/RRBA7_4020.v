(* RRBA7_4020.v — 5 machine-checked BB(7) RRBA proofs (shard 4020) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4020_00 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LD1LC_1LE0LF_1RB0RF_1LB0LG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4020_01 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RA0LD_1LE1RG_0LF0LB_0LG0RC_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4020_02 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RB_0LD1LE_1RA0LF_1LA0LE_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4020_03 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD0LC_0RA1LC_0RF1RA_0RB0RG_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4020_04 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LG0LD_0LE1LA_1RF0LB_1LE---_0RD1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
