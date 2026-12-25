(* RRBA7_2143.v — 1 machine-checked BB(7) RRBA proofs (shard 2143) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2143_00 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD0LB_1RE0LE_0RA0RA_0RC1RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
