(* RRBA7_1572.v — 1 machine-checked BB(7) RRBA proofs (shard 1572) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1572_00 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RD0LC_1LE1RF_1RB1LE_0LA1RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
