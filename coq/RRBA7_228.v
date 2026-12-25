(* RRBA7_228.v — 5 machine-checked BB(7) RRBA proofs (shard 228) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_228_00 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD0RG_1LE1RB_0LF1LA_0RB0LA_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_228_01 : ~halts (TM_from_str "1RB0RC_1RC0RB_1LD1LA_0LE0LC_0LA0LF_1LG---_1LE1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_228_02 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD0RB_0LD1LE_1LF---_0LA1LC_0LE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_228_03 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RE1LD_1RD0RB_1LF---_1LA1RF_1LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_228_04 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LD0RF_1RA0LE_---1LC_0RA0LC_1RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
