(* RRBA7_2240.v — 1 machine-checked BB(7) RRBA proofs (shard 2240) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2240_00 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RA1LA_0LG1LE_0LF1LC_0RD---_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
