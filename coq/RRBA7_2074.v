(* RRBA7_2074.v — 1 machine-checked BB(7) RRBA proofs (shard 2074) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2074_00 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD1RE_1LE0RC_1LG1RF_---0RB_0RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
