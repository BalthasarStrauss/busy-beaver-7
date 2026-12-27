(* RRBA7_2449.v — 1 machine-checked BB(7) RRBA proofs (shard 2449) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2449_00 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0RD_1LB0LC_1RB0LD_1RC1RG_1RF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
