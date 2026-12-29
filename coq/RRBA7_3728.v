(* RRBA7_3728.v — 1 machine-checked BB(7) RRBA proofs (shard 3728) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3728_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_0RB0RE_1LF1RA_0LA0LG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
