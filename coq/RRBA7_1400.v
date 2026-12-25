(* RRBA7_1400.v — 1 machine-checked BB(7) RRBA proofs (shard 1400) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1400_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LD_0RF1RB_0LC1LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
