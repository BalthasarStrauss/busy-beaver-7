(* RRBA7_1725.v — 1 machine-checked BB(7) RRBA proofs (shard 1725) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1725_00 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RD_0RF---_1RA0RB_1RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
