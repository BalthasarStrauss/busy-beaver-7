(* RRBA7_2512.v — 1 machine-checked BB(7) RRBA proofs (shard 2512) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2512_00 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1LG_1LE0RC_0LF0LE_1RF0RD_1RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
