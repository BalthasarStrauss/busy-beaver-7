(* RRBA7_1723.v — 1 machine-checked BB(7) RRBA proofs (shard 1723) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1723_00 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RC_1LA1LE_0LB0LD_0RC0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
