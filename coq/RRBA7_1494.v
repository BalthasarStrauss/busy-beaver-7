(* RRBA7_1494.v — 1 machine-checked BB(7) RRBA proofs (shard 1494) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1494_00 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LE1LC_1LF0RF_1RG---_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
