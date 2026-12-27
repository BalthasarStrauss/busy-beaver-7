(* RRBA7_2468.v — 1 machine-checked BB(7) RRBA proofs (shard 2468) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2468_00 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE1LD_1LA0RG_1RF1LB_0LE1RD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
