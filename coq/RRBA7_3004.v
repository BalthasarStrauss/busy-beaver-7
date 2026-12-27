(* RRBA7_3004.v — 1 machine-checked BB(7) RRBA proofs (shard 3004) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3004_00 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RB1LD_1RA0LC_1LC0RF_1RG---_1RC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
