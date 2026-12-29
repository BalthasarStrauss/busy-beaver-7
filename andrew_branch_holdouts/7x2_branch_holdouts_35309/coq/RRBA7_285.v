(* RRBA7_285.v — 1 machine-checked BB(7) RRBA proofs (shard 285) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_b4_k4_33000 mir=False *)
Lemma rrba_285_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_0RF0LD_1RA1RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 4%nat) 1%nat 4%nat 33000%N). vm_cast_no_check (eq_refl true). Qed.
