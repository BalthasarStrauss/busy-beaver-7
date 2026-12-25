(* RRBA7_2014.v — 1 machine-checked BB(7) RRBA proofs (shard 2014) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2014_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LC0LD_1RE0LA_0RF0LC_0RB1RA_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
