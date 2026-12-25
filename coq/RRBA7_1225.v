(* RRBA7_1225.v — 1 machine-checked BB(7) RRBA proofs (shard 1225) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1225_00 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LD0LC_1RE1LD_0LC1RF_0RD0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
