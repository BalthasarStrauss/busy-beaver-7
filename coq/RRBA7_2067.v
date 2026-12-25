(* RRBA7_2067.v — 1 machine-checked BB(7) RRBA proofs (shard 2067) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2067_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LC0RD_1LA1RD_1LG0LF_0LA0RG_1LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
