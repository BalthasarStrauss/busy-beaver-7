(* RRBA7_3835.v — 5 machine-checked BB(7) RRBA proofs (shard 3835) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3835_00 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RF_1LE1LF_1RB1LA_0LG1LB_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3835_01 : ~halts (TM_from_str "1RB1LE_1LC1LG_1LE1RD_1LF0RC_0LA1RF_1LG0RF_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3835_02 : ~halts (TM_from_str "1RB1RG_1LC0LG_0LF1LD_1LE---_1LF0LC_1RG0LE_1LA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3835_03 : ~halts (TM_from_str "1RB---_1LC0RB_1LF1LD_1LE0RD_1LA0RD_0LC1RG_1RD1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3835_04 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1RF_0RF---_0LG0RB_1RD1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
