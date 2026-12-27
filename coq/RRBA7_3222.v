(* RRBA7_3222.v — 1 machine-checked BB(7) RRBA proofs (shard 3222) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3222_00 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD---_0LB0RA_1LF1LF_0RC1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
