(* RRBA7_1811.v — 1 machine-checked BB(7) RRBA proofs (shard 1811) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1811_00 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RG_1LE---_1LA1LF_0LD0LD_1LG1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
