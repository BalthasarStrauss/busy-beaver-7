(* RRBA7_3311.v — 1 machine-checked BB(7) RRBA proofs (shard 3311) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3311_00 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RA1LD_1LE1LF_0RF---_0LB0LF_1RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
