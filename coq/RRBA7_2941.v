(* RRBA7_2941.v — 5 machine-checked BB(7) RRBA proofs (shard 2941) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2941_00 : ~halts (TM_from_str "1RB---_0LC1RE_1RA0LD_0RB1LB_1RF1RG_1RC0RD_0LG1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2941_01 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RC_1LA1RF_1LB1LA_0RA0RG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2941_02 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD1LC_0LB0RG_---0LA_1LD0LA_1RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2941_03 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD1RA_1LE0RG_1RB0LE_1LE0LC_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2941_04 : ~halts (TM_from_str "1RB0RE_1RC0RC_1RD0LF_1LE0RD_1RG1LF_0LB0LC_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
