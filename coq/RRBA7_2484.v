(* RRBA7_2484.v — 1 machine-checked BB(7) RRBA proofs (shard 2484) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2484_00 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LC0LD_1LA1LE_1LD0RB_1RB0LG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
