(* RRBA7_1016.v — 1 machine-checked BB(7) RRBA proofs (shard 1016) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1016_00 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RG1LD_1LE0LC_1RA0LF_0RG---_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
