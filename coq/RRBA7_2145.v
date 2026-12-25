(* RRBA7_2145.v — 1 machine-checked BB(7) RRBA proofs (shard 2145) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2145_00 : ~halts (TM_from_str "1RB---_0LC1LC_1RG1RD_0RE0RC_1LF0RD_0LF0LG_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
