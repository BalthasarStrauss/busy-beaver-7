(* RRBA7_2489.v — 1 machine-checked BB(7) RRBA proofs (shard 2489) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2489_00 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LA0RG_1RA1RE_1LB0RF_0LC1LB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
