(* RRBA7_261.v — 5 machine-checked BB(7) RRBA proofs (shard 261) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_261_00 : ~halts (TM_from_str "1RB0LG_1LC---_1LD1RC_0LE0LD_1RF0RC_1RG1LF_0RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_261_01 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE0LD_1LC1LC_1RA0LD_0RC0RG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_261_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_---0LD_1LA1LF_1RB0RG_0RC1LB_0LD0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_261_03 : ~halts (TM_from_str "1RB0LG_0RC1LF_0LD0RE_1LD1LE_0LA0RB_0LG---_1LB1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_261_04 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0RE_---0LE_1RF1LB_1LF1LC_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
