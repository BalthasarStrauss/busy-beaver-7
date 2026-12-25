(* RRBA7_1177.v — 1 machine-checked BB(7) RRBA proofs (shard 1177) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1177_00 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LD0LC_0RE1RA_1RB0RF_1RD---_1RE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
