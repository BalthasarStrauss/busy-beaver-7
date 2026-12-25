(* RRBA7_1266.v — 1 machine-checked BB(7) RRBA proofs (shard 1266) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1266_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_0LA1LA_0RC1RF_0RG---_1RE0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
