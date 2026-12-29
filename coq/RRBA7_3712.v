(* RRBA7_3712.v — 1 machine-checked BB(7) RRBA proofs (shard 3712) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3712_00 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0LE_1LC1LB_1LF1RA_0LG1LB_1LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
