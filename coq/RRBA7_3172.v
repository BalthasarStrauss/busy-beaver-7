(* RRBA7_3172.v — 1 machine-checked BB(7) RRBA proofs (shard 3172) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3172_00 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD1RD_1RE1RA_1LD0RG_0RB0LA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
