(* RRBA7_1083.v — 1 machine-checked BB(7) RRBA proofs (shard 1083) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1083_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_---1LA_1LG1RE_0LA1RG_1LE1LB_0LF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
