(* RRBA7_3061.v — 1 machine-checked BB(7) RRBA proofs (shard 3061) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3061_00 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0RE_1LE1LB_0LA0RF_0LD0LA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
