(* RRBA7_1226.v — 1 machine-checked BB(7) RRBA proofs (shard 1226) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1226_00 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RF_0LE1RB_0RF0LD_1RA1LA_1RE1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
