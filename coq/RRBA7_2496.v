(* RRBA7_2496.v — 1 machine-checked BB(7) RRBA proofs (shard 2496) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2496_00 : ~halts (TM_from_str "1RB---_0LC1RD_1LG1LA_1LE0RB_1LF0RF_1LC1LD_1RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
