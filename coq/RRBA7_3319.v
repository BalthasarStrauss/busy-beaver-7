(* RRBA7_3319.v — 1 machine-checked BB(7) RRBA proofs (shard 3319) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3319_00 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD---_1LB1RG_0LF0RE_1RB0LB_0RA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
