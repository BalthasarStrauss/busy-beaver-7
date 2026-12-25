(* RRBA7_1936.v — 1 machine-checked BB(7) RRBA proofs (shard 1936) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1936_00 : ~halts (TM_from_str "1RB0LC_0RC0RF_1RD0LE_1RE0RA_1LC0LE_0RG---_1RA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
