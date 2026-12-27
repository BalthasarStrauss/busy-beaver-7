(* RRBA7_2472.v — 1 machine-checked BB(7) RRBA proofs (shard 2472) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2472_00 : ~halts (TM_from_str "1RB1RE_1LC1LG_0RE0LD_1LB1LE_1LD0RF_0LB1RE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
