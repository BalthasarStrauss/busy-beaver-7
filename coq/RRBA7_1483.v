(* RRBA7_1483.v — 1 machine-checked BB(7) RRBA proofs (shard 1483) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1483_00 : ~halts (TM_from_str "1RB0LA_1LC1LE_1RD0LB_0LA0RE_1LF0RG_1LB1RB_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
