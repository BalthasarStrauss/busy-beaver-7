(* RRBA7_2005.v — 1 machine-checked BB(7) RRBA proofs (shard 2005) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2005_00 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LD1LA_0LE1LF_1RF1LF_0LA---_0RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
