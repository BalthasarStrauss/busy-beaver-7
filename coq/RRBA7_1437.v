(* RRBA7_1437.v — 1 machine-checked BB(7) RRBA proofs (shard 1437) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1437_00 : ~halts (TM_from_str "1RB0LB_1LC0LG_---0LD_1RE1LB_1RF1RA_0LE1RD_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
