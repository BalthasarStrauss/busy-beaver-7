(* RRBA7_3045.v — 1 machine-checked BB(7) RRBA proofs (shard 3045) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3045_00 : ~halts (TM_from_str "1RB---_1LC1LC_0RG0LD_1RE0LB_1RF1RA_1LD1RD_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
