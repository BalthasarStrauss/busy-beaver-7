(* RRBA7_483.v — 5 machine-checked BB(7) RRBA proofs (shard 483) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_483_00 : ~halts (TM_from_str "1RB1LC_0LA1RG_0LD0LC_0RE0LD_1RF1RB_1LA0RF_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_483_01 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1RA_0LF0LE_0RC0LE_1RE1LD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_483_02 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LC0LG_1LF0LA_1LA1LC_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_483_03 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RG_0LE0RB_0RF1LE_0LA1LD_0RD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_483_04 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RB_1LE1LG_0LA1LC_1LC0LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
