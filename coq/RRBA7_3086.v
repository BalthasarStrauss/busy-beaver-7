(* RRBA7_3086.v — 1 machine-checked BB(7) RRBA proofs (shard 3086) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3086_00 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1LF_1RE1LG_0LB1RF_1LC0RE_1RE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
