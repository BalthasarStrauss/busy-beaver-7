(* RRBA7_1123.v — 1 machine-checked BB(7) RRBA proofs (shard 1123) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1123_00 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RE_1LB0LD_1RA0RE_0RG---_0RD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
