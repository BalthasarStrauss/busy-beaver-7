(* RRBA7_3090.v — 1 machine-checked BB(7) RRBA proofs (shard 3090) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3090_00 : ~halts (TM_from_str "1RB0LF_0RC0RE_0RD0LE_1LD0LA_1RC---_0RA0LG_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
