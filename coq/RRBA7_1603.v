(* RRBA7_1603.v — 1 machine-checked BB(7) RRBA proofs (shard 1603) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1603_00 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1RG_1LE1RC_0LF0LE_1RB1LG_0LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
