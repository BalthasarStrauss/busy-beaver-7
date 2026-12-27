(* RRBA7_2488.v — 1 machine-checked BB(7) RRBA proofs (shard 2488) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2488_00 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LD_1RE1LF_1RA1LA_0RB0RG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
