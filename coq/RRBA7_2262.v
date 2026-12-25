(* RRBA7_2262.v — 1 machine-checked BB(7) RRBA proofs (shard 2262) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2262_00 : ~halts (TM_from_str "1RB0RG_1LC---_1LG1LD_0LE1LB_0RE0RF_1RE1LB_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
