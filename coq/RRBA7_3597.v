(* RRBA7_3597.v — 1 machine-checked BB(7) RRBA proofs (shard 3597) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3597_00 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0RA_1LE---_0RB1LF_1RA0LE_1LE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
