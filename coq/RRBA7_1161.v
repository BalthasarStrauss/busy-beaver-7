(* RRBA7_1161.v — 1 machine-checked BB(7) RRBA proofs (shard 1161) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1161_00 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD1RA_0LA0LE_1RG1LF_1LB1RD_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
