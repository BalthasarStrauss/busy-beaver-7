(* RRBA7_1606.v — 1 machine-checked BB(7) RRBA proofs (shard 1606) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1606_00 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LF1LA_1LB1RE_0RD0RC_1LG---_1LA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
