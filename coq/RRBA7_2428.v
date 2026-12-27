(* RRBA7_2428.v — 1 machine-checked BB(7) RRBA proofs (shard 2428) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2428_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD1RF_1RE1LA_0LE1LD_0RB1RG_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
