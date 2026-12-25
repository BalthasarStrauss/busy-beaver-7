(* RRBA7_2086.v — 1 machine-checked BB(7) RRBA proofs (shard 2086) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2086_00 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0LC_1LE---_0RG0RF_0RB1RE_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
