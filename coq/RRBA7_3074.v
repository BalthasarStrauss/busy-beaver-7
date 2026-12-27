(* RRBA7_3074.v — 1 machine-checked BB(7) RRBA proofs (shard 3074) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3074_00 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD1RF_0RF1LE_1RA0LD_1RG---_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
