(* RRBA7_3737.v — 1 machine-checked BB(7) RRBA proofs (shard 3737) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3737_00 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RF1LD_0RB0LC_0RE1RC_1RA0LA_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
