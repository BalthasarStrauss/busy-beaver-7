(* RRBA7_3164.v — 1 machine-checked BB(7) RRBA proofs (shard 3164) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3164_00 : ~halts (TM_from_str "1RB0RD_1LC0RE_1RD1LB_1RF1LE_1RG0LD_0RA0RC_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
