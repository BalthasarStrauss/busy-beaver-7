(* RRBA7_2249.v — 1 machine-checked BB(7) RRBA proofs (shard 2249) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2249_00 : ~halts (TM_from_str "1RB1LF_1RC1LF_1RD1RA_1LE1RF_1RC0LA_0RD0RG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
