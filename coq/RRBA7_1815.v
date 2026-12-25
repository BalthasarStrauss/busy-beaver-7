(* RRBA7_1815.v — 1 machine-checked BB(7) RRBA proofs (shard 1815) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1815_00 : ~halts (TM_from_str "1RB1RE_0LC0RE_0LG1LD_0RB0RF_1RA0LA_---1LC_1LD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
