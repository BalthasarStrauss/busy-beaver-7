(* RRBA7_2424.v — 1 machine-checked BB(7) RRBA proofs (shard 2424) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2424_00 : ~halts (TM_from_str "1RB1LB_1RC1RF_1RD0RA_0LE0RB_1LF0LA_0LC0LG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
