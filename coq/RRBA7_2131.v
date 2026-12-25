(* RRBA7_2131.v — 1 machine-checked BB(7) RRBA proofs (shard 2131) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2131_00 : ~halts (TM_from_str "1RB1LA_0LC0RF_0LE1LD_1LB0LG_1LF---_1RA1RF_0RE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
