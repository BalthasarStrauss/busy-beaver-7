(* RRBA7_1709.v — 1 machine-checked BB(7) RRBA proofs (shard 1709) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1709_00 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RF_1LA0RC_1LB1LF_1LB1LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
