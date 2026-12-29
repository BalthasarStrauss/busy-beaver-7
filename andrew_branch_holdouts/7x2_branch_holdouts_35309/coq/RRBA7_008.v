(* RRBA7_008.v — 1 machine-checked BB(7) RRBA proofs (shard 8) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_008_00 : ~halts (TM_from_str "1RB---_0LC1RC_1RA1LD_1LE0LD_1RF0RC_1LD1RG_1RE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
