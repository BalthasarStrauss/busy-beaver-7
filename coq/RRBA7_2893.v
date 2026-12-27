(* RRBA7_2893.v — 1 machine-checked BB(7) RRBA proofs (shard 2893) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2893_00 : ~halts (TM_from_str "1RB1RG_0RC1LE_1RD---_0LB0RA_1LF1RE_0RC1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
