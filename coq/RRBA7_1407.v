(* RRBA7_1407.v — 1 machine-checked BB(7) RRBA proofs (shard 1407) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1407_00 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RG_0LE0LD_0RF0RC_1LG0RA_1RB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
