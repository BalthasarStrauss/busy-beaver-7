(* RRBA7_2308.v — 1 machine-checked BB(7) RRBA proofs (shard 2308) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2308_00 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LE0RD_1RE0RB_1RF0LE_0RB1RA_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
