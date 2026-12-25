(* RRBA7_1636.v — 1 machine-checked BB(7) RRBA proofs (shard 1636) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1636_00 : ~halts (TM_from_str "1RB0LA_1RC0RA_1RD---_1LD0LE_1RF1LE_1LA1RG_1RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
