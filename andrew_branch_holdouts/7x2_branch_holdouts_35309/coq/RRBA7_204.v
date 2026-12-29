(* RRBA7_204.v — 1 machine-checked BB(7) RRBA proofs (shard 204) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_204_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD0LC_1RD0RB_1RF0RB_1RA1LC_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
