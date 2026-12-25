(* RRBA7_1071.v — 1 machine-checked BB(7) RRBA proofs (shard 1071) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1071_00 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0RF_1LE1RG_0LG0RF_0RA1LE_1RC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
