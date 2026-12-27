(* RRBA7_3060.v — 1 machine-checked BB(7) RRBA proofs (shard 3060) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3060_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LF1LD_0RB0LC_0LF1RD_0LA1LB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
