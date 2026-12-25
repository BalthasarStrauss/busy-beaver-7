(* RRBA7_1485.v — 1 machine-checked BB(7) RRBA proofs (shard 1485) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1485_00 : ~halts (TM_from_str "1RB0LD_1RC0LE_0RD---_1RE0LG_1RF0RB_1LA1RD_1RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
