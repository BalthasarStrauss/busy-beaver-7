(* RRBA7_2018.v — 1 machine-checked BB(7) RRBA proofs (shard 2018) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2018_00 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD---_1LE0RG_0LE1RF_1LF1RA_0RC1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
