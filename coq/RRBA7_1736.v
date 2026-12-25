(* RRBA7_1736.v — 1 machine-checked BB(7) RRBA proofs (shard 1736) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1736_00 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_1RF0LA_1RF1RB_1LC1LF_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
