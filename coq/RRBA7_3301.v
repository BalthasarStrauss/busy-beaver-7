(* RRBA7_3301.v — 1 machine-checked BB(7) RRBA proofs (shard 3301) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3301_00 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD0LG_1RE1RB_1LF1LD_0RA0LB_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
