(* RRBA7_1547.v — 1 machine-checked BB(7) RRBA proofs (shard 1547) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1547_00 : ~halts (TM_from_str "1RB1LD_0LC0LB_1RD1LD_1RE1RF_1RG1RA_---0RD_1LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
