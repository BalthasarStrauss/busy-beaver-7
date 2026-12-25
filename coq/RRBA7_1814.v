(* RRBA7_1814.v — 1 machine-checked BB(7) RRBA proofs (shard 1814) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1814_00 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LE1LD_1LB---_0RA1LF_1LA0LG_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
