(* RRBA7_1009.v — 1 machine-checked BB(7) RRBA proofs (shard 1009) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1009_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA---_1RF0LE_0RA1RG_1RG1RD_0LA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
