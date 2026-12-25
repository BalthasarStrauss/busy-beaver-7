(* RRBA7_2254.v — 1 machine-checked BB(7) RRBA proofs (shard 2254) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2254_00 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD0LF_1RE1RB_1LF---_0RA0LB_0LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
