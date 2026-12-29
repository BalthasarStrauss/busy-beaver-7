(* RRBA7_3718.v — 1 machine-checked BB(7) RRBA proofs (shard 3718) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3718_00 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1RF_1LE---_1LA1RA_0RE1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
