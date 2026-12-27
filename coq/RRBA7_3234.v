(* RRBA7_3234.v — 1 machine-checked BB(7) RRBA proofs (shard 3234) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3234_00 : ~halts (TM_from_str "1RB0LG_0RC1RD_1RD0LE_1LC1RE_1RA0LF_---1LG_0RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
