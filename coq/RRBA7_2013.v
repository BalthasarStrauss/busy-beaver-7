(* RRBA7_2013.v — 1 machine-checked BB(7) RRBA proofs (shard 2013) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2013_00 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LG0RB_0LE1LF_1RF0LC_0RB---_0LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
