(* RRBA7_4014.v — 5 machine-checked BB(7) RRBA proofs (shard 4014) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4014_00 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RE_1RF0LC_0LD0RG_1RA0RF_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4014_01 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LF0RD_1RB1RE_---0RF_0LA1LG_1RC0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4014_02 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LE1LD_1LA0RA_0RA1LF_0LG---_0LE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4014_03 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LE1LD_1LA0RA_0RA1LF_0LG---_0LE0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4014_04 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LF_1LA0RG_1RB1RA_1LD---_0LD1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
