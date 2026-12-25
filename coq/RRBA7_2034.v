(* RRBA7_2034.v — 1 machine-checked BB(7) RRBA proofs (shard 2034) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2034_00 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0LF_1RA0LD_0RG1RC_0RB1RF_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
