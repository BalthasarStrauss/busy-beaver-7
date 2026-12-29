(* RRBA7_3574.v — 1 machine-checked BB(7) RRBA proofs (shard 3574) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3574_00 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD---_0LF1LA_1LF1LE_1RB1LG_1RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
