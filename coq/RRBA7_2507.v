(* RRBA7_2507.v — 1 machine-checked BB(7) RRBA proofs (shard 2507) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2507_00 : ~halts (TM_from_str "1RB---_1LC1RA_0LG0RD_0RB0RE_1RF0LB_0RD1LD_1LD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
