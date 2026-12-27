(* RRBA7_3007.v — 1 machine-checked BB(7) RRBA proofs (shard 3007) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3007_00 : ~halts (TM_from_str "1RB1RE_0RC1RC_1RD0LA_1LE---_1RG0LF_0RA1LG_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
