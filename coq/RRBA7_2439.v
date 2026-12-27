(* RRBA7_2439.v — 1 machine-checked BB(7) RRBA proofs (shard 2439) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2439_00 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LB0RB_1RE1RD_1RA0LF_0RA1LG_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
