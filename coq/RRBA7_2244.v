(* RRBA7_2244.v — 1 machine-checked BB(7) RRBA proofs (shard 2244) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2244_00 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LF1LA_1LD1RE_0LF1RB_1LA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
