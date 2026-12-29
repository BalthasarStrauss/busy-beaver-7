(* RRBA7_3770.v — 5 machine-checked BB(7) RRBA proofs (shard 3770) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3770_00 : ~halts (TM_from_str "1RB1LC_0RC0RG_0LD0LA_0RE1RE_1LF0RB_1RD1RA_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3770_01 : ~halts (TM_from_str "1RB1LC_1RC0LB_0LD0RF_1RF1LE_0LA0LD_0RE1RG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3770_02 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD1RC_0LA1RF_0LB0RB_0LE1RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3770_03 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LD0RA_0LE1LG_1LB1LE_0LC0LB_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3770_04 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LG0LD_1LE0RA_1LA1LF_---0LC_0RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
