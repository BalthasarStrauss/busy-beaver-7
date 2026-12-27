(* RRBA7_3218.v — 1 machine-checked BB(7) RRBA proofs (shard 3218) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3218_00 : ~halts (TM_from_str "1RB1RG_0LC1RD_---1LD_1LE1RF_0RF1LG_1RC0RA_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
