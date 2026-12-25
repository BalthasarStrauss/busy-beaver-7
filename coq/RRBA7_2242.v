(* RRBA7_2242.v — 1 machine-checked BB(7) RRBA proofs (shard 2242) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2242_00 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE0LF_1LD1RG_1LA1LD_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
