(* RRBA7_1470.v — 1 machine-checked BB(7) RRBA proofs (shard 1470) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1470_00 : ~halts (TM_from_str "1RB0RE_1RC1RE_1LD1RG_1RA0LE_0LD0LF_1LD0RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
