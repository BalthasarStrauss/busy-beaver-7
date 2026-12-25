(* RRBA7_1951.v — 1 machine-checked BB(7) RRBA proofs (shard 1951) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1951_00 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LA---_0RA1LE_0RF0LB_1RA0LE_1RF0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
