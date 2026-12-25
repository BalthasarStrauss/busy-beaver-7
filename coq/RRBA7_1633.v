(* RRBA7_1633.v — 1 machine-checked BB(7) RRBA proofs (shard 1633) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1633_00 : ~halts (TM_from_str "1RB1LC_1RC---_1RD1RG_1RE1RF_1LF1RA_0LG0LF_1RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
