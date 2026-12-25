(* RRBA7_1689.v — 1 machine-checked BB(7) RRBA proofs (shard 1689) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1689_00 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD---_0LE0RF_1LA1LE_0RC0LE_1RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
