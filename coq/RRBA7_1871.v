(* RRBA7_1871.v — 1 machine-checked BB(7) RRBA proofs (shard 1871) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1871_00 : ~halts (TM_from_str "1RB0LA_0LC1LE_0RE0RD_1LA1RG_0LF1LB_1RG---_1RD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
