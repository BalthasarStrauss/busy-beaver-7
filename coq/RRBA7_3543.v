(* RRBA7_3543.v — 1 machine-checked BB(7) RRBA proofs (shard 3543) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3543_00 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RB0LD_1LE1RE_0LC0RE_1RA1RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
