(* RRBA7_1236.v — 1 machine-checked BB(7) RRBA proofs (shard 1236) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1236_00 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1RF0LE_1LG1RG_1RE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
