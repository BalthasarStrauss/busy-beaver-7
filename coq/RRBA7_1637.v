(* RRBA7_1637.v — 1 machine-checked BB(7) RRBA proofs (shard 1637) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1637_00 : ~halts (TM_from_str "1RB0LF_0LC---_1RE1RD_0RC1LG_0LE1LF_0LD0RC_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
