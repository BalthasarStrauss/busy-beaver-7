(* RRBA7_1900.v — 1 machine-checked BB(7) RRBA proofs (shard 1900) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1900_00 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0RG_1LE1RC_0LA0LE_1RA0RB_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
