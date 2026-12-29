(* RRBA7_3715.v — 1 machine-checked BB(7) RRBA proofs (shard 3715) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3715_00 : ~halts (TM_from_str "1RB1RD_1LC0LF_---0LD_1RE1LB_1RA1LA_0RG1RF_1RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
