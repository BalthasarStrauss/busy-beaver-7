(* RRBA7_1546.v — 1 machine-checked BB(7) RRBA proofs (shard 1546) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1546_00 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0RA_1RE---_1LF1RE_1LA0LF_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
