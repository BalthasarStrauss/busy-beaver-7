(* RRBA7_1229.v — 1 machine-checked BB(7) RRBA proofs (shard 1229) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1229_00 : ~halts (TM_from_str "1RB---_0LC0RF_1RD1LB_0RE0RB_1RB0LC_0RG0LB_0RA1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
