(* RRBA7_2017.v — 1 machine-checked BB(7) RRBA proofs (shard 2017) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2017_00 : ~halts (TM_from_str "1RB0LA_0LC---_1RD1LC_1RG1RE_1RF0RD_1LG0RF_1LA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
