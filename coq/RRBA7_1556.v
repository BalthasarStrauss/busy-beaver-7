(* RRBA7_1556.v — 1 machine-checked BB(7) RRBA proofs (shard 1556) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1556_00 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RF1LD_0LE0LA_1RA0RA_---1RG_1RE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
