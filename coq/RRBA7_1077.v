(* RRBA7_1077.v — 1 machine-checked BB(7) RRBA proofs (shard 1077) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1077_00 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RA1LD_1RE1LF_1LF1RF_1RA0LC_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
