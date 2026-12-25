(* RRBA7_1338.v — 1 machine-checked BB(7) RRBA proofs (shard 1338) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1338_00 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD0LF_---1LE_1RF0LB_1RF0RA_0LG0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
