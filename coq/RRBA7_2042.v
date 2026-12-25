(* RRBA7_2042.v — 1 machine-checked BB(7) RRBA proofs (shard 2042) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2042_00 : ~halts (TM_from_str "1RB0LD_1RC1LD_0RD0RA_1LE1RF_0LB0RC_0RG0LF_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
