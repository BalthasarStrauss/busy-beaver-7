(* RRBA7_2077.v — 1 machine-checked BB(7) RRBA proofs (shard 2077) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2077_00 : ~halts (TM_from_str "1RB1RD_1RC1RA_0RD0RG_1LE1RG_1RE0LF_0LC0LA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
