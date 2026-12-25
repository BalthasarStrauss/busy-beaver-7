(* RRBA7_1097.v — 1 machine-checked BB(7) RRBA proofs (shard 1097) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1097_00 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RB1LD_0LB1LF_0RA1RG_---0LE_1LG0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
