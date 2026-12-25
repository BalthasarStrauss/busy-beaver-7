(* RRBA7_1095.v — 1 machine-checked BB(7) RRBA proofs (shard 1095) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1095_00 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD1RA_1LE0RC_0RG0LA_---1LE_1RD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
