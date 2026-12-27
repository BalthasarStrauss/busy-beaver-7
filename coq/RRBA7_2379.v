(* RRBA7_2379.v — 1 machine-checked BB(7) RRBA proofs (shard 2379) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2379_00 : ~halts (TM_from_str "1RB0RD_0RC1RE_1LD---_1RB1RG_1LF1RA_0RE1LG_1RD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
