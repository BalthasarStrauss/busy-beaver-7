(* RRBA7_1451.v — 1 machine-checked BB(7) RRBA proofs (shard 1451) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1451_00 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LC0LA_1LF1LB_1LG---_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
