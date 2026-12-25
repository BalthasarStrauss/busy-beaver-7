(* RRBA7_2261.v — 1 machine-checked BB(7) RRBA proofs (shard 2261) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2261_00 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1RA_1LE1LF_1RC0LD_0RG0RE_1RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
