(* RRBA7_3853.v — 5 machine-checked BB(7) RRBA proofs (shard 3853) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3853_00 : ~halts (TM_from_str "1RB0RG_0LC1LD_1RD1LB_0RE1RF_1LE1RF_1RA0LC_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3853_01 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD0RA_0LE---_1RE1LF_0LA1LA_1LD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3853_02 : ~halts (TM_from_str "1RB0RG_1RC1RB_0LD0RA_1LE0RC_0LA0LF_1RA1LE_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3853_03 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LA0RD_0RF1LA_1LF---_0LA0LG_1RD1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3853_04 : ~halts (TM_from_str "1RB1RC_1LA1RG_---1LD_1LE0LD_1RF1LA_1RG0RA_1RB0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
