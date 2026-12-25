(* RRBA7_1014.v — 1 machine-checked BB(7) RRBA proofs (shard 1014) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1014_00 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RD0RD_0LF1RE_1LA0RD_0LF1LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
