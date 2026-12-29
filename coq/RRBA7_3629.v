(* RRBA7_3629.v — 1 machine-checked BB(7) RRBA proofs (shard 3629) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3629_00 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LC0LD_1LE1LC_1RB1RA_1RE0LG_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
