(* RRBA7_1419.v — 1 machine-checked BB(7) RRBA proofs (shard 1419) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1419_00 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_1LE0RC_0LF0RA_0RB1LG_0LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
