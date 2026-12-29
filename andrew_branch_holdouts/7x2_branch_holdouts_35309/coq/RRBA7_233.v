(* RRBA7_233.v — 1 machine-checked BB(7) RRBA proofs (shard 233) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_233_00 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_0RF1LG_1RG---_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
