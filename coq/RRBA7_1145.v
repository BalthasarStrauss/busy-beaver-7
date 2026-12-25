(* RRBA7_1145.v — 5 machine-checked BB(7) RRBA proofs (shard 1145) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1145_00 : ~halts (TM_from_str "1RB0LA_1RC1LE_1LD1RF_---1LB_0LB0LC_1LA0RG_1LG1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1145_01 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1RG1RC_1LE0LD_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1145_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LC_0RE0LF_0RF1RA_1RG1LA_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1145_03 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RB_0LE1LD_0LF0LG_0RA1LE_0LF1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1145_04 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA0RE_1LA0RG_0LC1RB_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
