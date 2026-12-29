(* RRBA7_3619.v — 1 machine-checked BB(7) RRBA proofs (shard 3619) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3619_00 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RF1LA_1RA0LE_1LD1RA_0RD0RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
