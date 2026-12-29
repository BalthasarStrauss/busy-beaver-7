(* RRBA7_3680.v — 5 machine-checked BB(7) RRBA proofs (shard 3680) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3680_00 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD0LB_1LE---_0RF1LC_0RG1RF_0RA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3680_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RA1LD_0RE0LG_---1LA_1LG1RA_0LA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3680_02 : ~halts (TM_from_str "1RB0RF_1RC1LA_1RD0RC_0LE0RA_1LB1LD_1LB0LG_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3680_03 : ~halts (TM_from_str "1RB1LD_0LC1LG_1RA0RD_1RE---_1LF0RA_0LB1RB_1LD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3680_04 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RC_0LA0RA_1LB1LF_0RG0LG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
