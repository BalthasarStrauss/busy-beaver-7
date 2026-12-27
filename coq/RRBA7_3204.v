(* RRBA7_3204.v — 1 machine-checked BB(7) RRBA proofs (shard 3204) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3204_00 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_1RA1RE_0LF1RB_0LD1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
