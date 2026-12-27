(* RRBA7_3322.v — 1 machine-checked BB(7) RRBA proofs (shard 3322) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3322_00 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RG_1LB0LF_1LD0LE_0LD1RB_1RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
