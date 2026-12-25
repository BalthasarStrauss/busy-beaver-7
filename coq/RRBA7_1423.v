(* RRBA7_1423.v — 1 machine-checked BB(7) RRBA proofs (shard 1423) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1423_00 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RF_1LB1LE_0RA0LD_1RG---_0RE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
