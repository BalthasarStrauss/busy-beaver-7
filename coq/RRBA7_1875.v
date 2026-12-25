(* RRBA7_1875.v — 1 machine-checked BB(7) RRBA proofs (shard 1875) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1875_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_1LF1LE_1LG0LD_1LA---_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
