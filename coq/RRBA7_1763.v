(* RRBA7_1763.v — 1 machine-checked BB(7) RRBA proofs (shard 1763) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1763_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LC_1RD0RB_1LF1LD_1RG---_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
