(* RRBA7_1217.v — 1 machine-checked BB(7) RRBA proofs (shard 1217) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1217_00 : ~halts (TM_from_str "1RB---_1LC0RE_1LG1RD_1LF1RE_1RD0RD_1LB0LF_0LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
