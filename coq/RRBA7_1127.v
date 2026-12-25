(* RRBA7_1127.v — 1 machine-checked BB(7) RRBA proofs (shard 1127) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1127_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LE1LB_1LC1RF_0RB---_0RA1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
