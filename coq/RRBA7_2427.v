(* RRBA7_2427.v — 1 machine-checked BB(7) RRBA proofs (shard 2427) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2427_00 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RE_1LB0LD_1RA0RC_1LG0LE_1RD0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
