(* RRBA7_2256.v — 1 machine-checked BB(7) RRBA proofs (shard 2256) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2256_00 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1RE_1LB0LB_1LB1RG_1RG1LD_1RE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
