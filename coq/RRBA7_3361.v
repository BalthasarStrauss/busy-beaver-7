(* RRBA7_3361.v — 5 machine-checked BB(7) RRBA proofs (shard 3361) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3361_00 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LD0LC_1RE0LA_---0RA_1RG1LD_0RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3361_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LF0LD_0LE---_1RF0LG_0RA0LF_0RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3361_02 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LC_1LE0LG_0RF---_1RA0LE_0LA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3361_03 : ~halts (TM_from_str "1RB0RG_0RC0LE_0RD1RA_1LE---_1LF1LE_1LB1RF_1RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3361_04 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LD0LC_0LE0LG_1LF0RA_1RE---_1RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
