(* RRBA7_4166.v — 5 machine-checked BB(7) RRBA proofs (shard 4166) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4166_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RA1LD_1RE1LA_0RD0LF_0LC1LE_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4166_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_1LA0LE_1LC1LF_0RA---_1RA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4166_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RG_1RE0RD_1LF---_1LA0LE_0RF0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4166_03 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RF1LD_1LE0LE_0LB0LE_0RG---_1RA1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4166_04 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LF1LD_1RA0LC_0RA1RG_0LE1LD_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
