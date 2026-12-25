(* RRBA7_1624.v — 1 machine-checked BB(7) RRBA proofs (shard 1624) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1624_00 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0RG_1LF0LE_1RG0LF_0RB1LE_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
