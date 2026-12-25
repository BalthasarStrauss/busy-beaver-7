(* RRBA7_1528.v — 1 machine-checked BB(7) RRBA proofs (shard 1528) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1528_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RE_0LE---_1LA1LE_1RG1RA_1LB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
