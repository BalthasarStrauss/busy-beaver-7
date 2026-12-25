(* RRBA7_1213.v — 1 machine-checked BB(7) RRBA proofs (shard 1213) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1213_00 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RB1LD_1RE0LF_1RA1RA_---1LC_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
