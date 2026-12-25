(* RRBA7_2300.v — 1 machine-checked BB(7) RRBA proofs (shard 2300) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2300_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_1LE0RD_1RF1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
