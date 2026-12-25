(* RRBA7_1729.v — 1 machine-checked BB(7) RRBA proofs (shard 1729) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1729_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LG1LD_1LE---_0RF1LG_1RD0RA_1RF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
