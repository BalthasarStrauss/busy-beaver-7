(* RRBA7_3053.v — 1 machine-checked BB(7) RRBA proofs (shard 3053) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3053_00 : ~halts (TM_from_str "1RB0LD_0RC1LC_0RD0RA_1LE1RG_0LF0RC_1LC1LA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
