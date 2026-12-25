(* RRBA7_2090.v — 1 machine-checked BB(7) RRBA proofs (shard 2090) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2090_00 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1RD_0RB1LE_1LA1LG_1LC1RB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
