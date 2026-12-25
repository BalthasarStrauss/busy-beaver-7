(* RRBA7_1533.v — 1 machine-checked BB(7) RRBA proofs (shard 1533) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1533_00 : ~halts (TM_from_str "1RB1LF_1RC1LC_1LD0RC_0LA1LE_0RB0LB_---0LG_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
