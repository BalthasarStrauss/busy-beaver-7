(* RRBA7_1852.v — 1 machine-checked BB(7) RRBA proofs (shard 1852) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1852_00 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RA_1LB0LG_0RF1RD_0RA0LG_0LD1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
