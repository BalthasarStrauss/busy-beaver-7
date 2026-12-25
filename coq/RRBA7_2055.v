(* RRBA7_2055.v — 1 machine-checked BB(7) RRBA proofs (shard 2055) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2055_00 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1LE_1LA---_1RA0LF_1LB1LE_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
