(* RRBA7_1424.v — 1 machine-checked BB(7) RRBA proofs (shard 1424) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1424_00 : ~halts (TM_from_str "1RB1LG_1LC---_1RF1LD_1RE0LB_1LB0RE_1LA1RF_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
