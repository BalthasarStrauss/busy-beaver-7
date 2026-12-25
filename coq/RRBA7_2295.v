(* RRBA7_2295.v — 1 machine-checked BB(7) RRBA proofs (shard 2295) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2295_00 : ~halts (TM_from_str "1RB0RG_1RC1LA_1LD---_1LF1RE_1RG0RD_0LA0LF_1RD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
