(* RRBA7_1046.v — 1 machine-checked BB(7) RRBA proofs (shard 1046) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1046_00 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD1RF_0LE0LD_1RE0RC_1RG0RC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
