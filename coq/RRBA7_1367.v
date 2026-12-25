(* RRBA7_1367.v — 1 machine-checked BB(7) RRBA proofs (shard 1367) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1367_00 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RB_1RE0LA_0RF0LG_1LC1RA_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
