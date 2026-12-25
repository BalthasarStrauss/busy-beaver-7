(* RRBA7_1525.v — 1 machine-checked BB(7) RRBA proofs (shard 1525) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1525_00 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RC1RE_1RG0RF_---1LD_1RA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
