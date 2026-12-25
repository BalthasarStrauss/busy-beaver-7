(* RRBA7_2156.v — 1 machine-checked BB(7) RRBA proofs (shard 2156) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2156_00 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RA_1LE0LD_0LF1LE_1LG1RG_1RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
