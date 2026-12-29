(* RRBA7_3631.v — 1 machine-checked BB(7) RRBA proofs (shard 3631) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3631_00 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1LA_0LA0RE_1RA1LF_0LG---_0RC1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
