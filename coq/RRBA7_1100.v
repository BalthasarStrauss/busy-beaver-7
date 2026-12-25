(* RRBA7_1100.v — 1 machine-checked BB(7) RRBA proofs (shard 1100) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1100_00 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RE_0LC0RB_1LF0RG_0RC1LA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
