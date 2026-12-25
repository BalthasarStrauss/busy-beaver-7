(* RRBA7_1585.v — 1 machine-checked BB(7) RRBA proofs (shard 1585) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1585_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0RE_1RE0LD_1LA1RE_1RG0RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
