(* RRBA7_1188.v — 1 machine-checked BB(7) RRBA proofs (shard 1188) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1188_00 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD1RC_1RE1LF_0RG0LD_1LB1LE_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
