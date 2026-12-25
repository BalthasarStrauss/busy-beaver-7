(* RRBA7_1598.v — 1 machine-checked BB(7) RRBA proofs (shard 1598) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1598_00 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1LF_1RE0LB_0LC1RF_1LC0RE_1LA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
