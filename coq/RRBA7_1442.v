(* RRBA7_1442.v — 1 machine-checked BB(7) RRBA proofs (shard 1442) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1442_00 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RD_1RF1RE_---0RC_0RB1LG_0LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
