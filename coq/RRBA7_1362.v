(* RRBA7_1362.v — 1 machine-checked BB(7) RRBA proofs (shard 1362) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1362_00 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE0RA_1RD1LF_1RA0RG_1RE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
