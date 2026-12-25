(* RRBA7_1735.v — 1 machine-checked BB(7) RRBA proofs (shard 1735) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1735_00 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LF1LD_1LE1LG_0RA---_1RA0RF_1RF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
