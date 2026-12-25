(* RRBA7_2194.v — 1 machine-checked BB(7) RRBA proofs (shard 2194) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2194_00 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0LE_0LB0RA_1LF1RA_1RD0LG_0LD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
