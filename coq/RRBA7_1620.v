(* RRBA7_1620.v — 1 machine-checked BB(7) RRBA proofs (shard 1620) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1620_00 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RE0RA_1RA1RF_0RG---_1RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
