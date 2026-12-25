(* RRBA7_1638.v — 1 machine-checked BB(7) RRBA proofs (shard 1638) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1638_00 : ~halts (TM_from_str "1RB0LC_1LC0RB_1LE1LD_1LA1LG_0RF---_1LC1RF_0LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
