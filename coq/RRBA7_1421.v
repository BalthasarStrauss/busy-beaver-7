(* RRBA7_1421.v — 1 machine-checked BB(7) RRBA proofs (shard 1421) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1421_00 : ~halts (TM_from_str "1RB---_1RC1RB_0LD1RA_1RE1LD_1LG1RF_1RD0RE_0LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
