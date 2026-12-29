(* RRBA7_005.v — 1 machine-checked BB(7) RRBA proofs (shard 5) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_005_00 : ~halts (TM_from_str "1RB---_1LC0LE_1RE1LD_1LB0LC_0RF0RE_1LG0LC_1LF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
