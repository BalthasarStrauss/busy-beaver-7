(* RRBA7_3030.v — 1 machine-checked BB(7) RRBA proofs (shard 3030) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3030_00 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA1RD_0RC---_1LF0RB_1LG1LE_1LC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
