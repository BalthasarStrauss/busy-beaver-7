(* RRBA7_1197.v — 1 machine-checked BB(7) RRBA proofs (shard 1197) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1197_00 : ~halts (TM_from_str "1RB1RG_0RC1RB_1RD1LE_0RE0RA_1LF---_0RC1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
