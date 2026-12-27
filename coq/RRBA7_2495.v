(* RRBA7_2495.v — 1 machine-checked BB(7) RRBA proofs (shard 2495) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2495_00 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD1RA_1LB1LG_0LD1LF_---0LD_0RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
