(* RRBA7_3726.v — 1 machine-checked BB(7) RRBA proofs (shard 3726) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3726_00 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RE0LD_0LB0LF_0LA1RA_1RF1LD_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
