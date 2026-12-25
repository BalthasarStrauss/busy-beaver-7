(* RRBA7_1711.v — 1 machine-checked BB(7) RRBA proofs (shard 1711) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1711_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB0LG_1RE---_0RC1RF_0RA1RE_1LC0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
