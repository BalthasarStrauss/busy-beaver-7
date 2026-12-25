(* RRBA7_2037.v — 1 machine-checked BB(7) RRBA proofs (shard 2037) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2037_00 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RE1LD_1LB0LA_0RF0RE_1LF0LC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
