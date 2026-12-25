(* RRBA7_1194.v — 1 machine-checked BB(7) RRBA proofs (shard 1194) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1194_00 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA1LD_1LE0RG_0RB0RD_0LE1RE_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
