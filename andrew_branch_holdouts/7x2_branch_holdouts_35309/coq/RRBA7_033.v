(* RRBA7_033.v — 1 machine-checked BB(7) RRBA proofs (shard 33) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_033_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LF1LE_1RE0LA_1LG---_1LC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
