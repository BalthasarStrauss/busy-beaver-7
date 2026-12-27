(* RRBA7_3146.v — 1 machine-checked BB(7) RRBA proofs (shard 3146) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3146_00 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD1LC_0LE0LC_0RA0RF_0RG0LC_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
