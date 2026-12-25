(* RRBA7_179.v — 5 machine-checked BB(7) RRBA proofs (shard 179) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_179_00 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD---_0LE0RG_1LA1LF_0LD0LF_0RA1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_179_01 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LA0LD_0LB---_0LF0RF_1RD0RG_0RA0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_179_02 : ~halts (TM_from_str "1RB1LG_1LC1LC_1LD1RC_1RF1LE_1LB0LD_1LA0RF_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_179_03 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RD1LB_0RA1LB_0RF---_1RG0RD_1RB1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_179_04 : ~halts (TM_from_str "1RB0LE_0LC---_1LE1RD_1RC0RC_0RG1LF_0LA0LD_0RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
