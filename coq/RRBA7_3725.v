(* RRBA7_3725.v — 1 machine-checked BB(7) RRBA proofs (shard 3725) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3725_00 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RE_1LF1LB_1RA1RG_1RC0RE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
