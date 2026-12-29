(* RRBA7_000.v — 1 machine-checked BB(7) RRBA proofs (shard 0) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_000_00 : ~halts (TM_from_str "1RB0LE_1LC1LB_1RA1LD_1RE0LG_0RG0LF_---0LD_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
