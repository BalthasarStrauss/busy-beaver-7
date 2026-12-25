(* RRBA7_1084.v — 1 machine-checked BB(7) RRBA proofs (shard 1084) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1084_00 : ~halts (TM_from_str "1RB1LG_1LC0LA_0RE1RD_1LA1RE_1LF0RD_1LB1LE_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
