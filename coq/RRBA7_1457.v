(* RRBA7_1457.v — 1 machine-checked BB(7) RRBA proofs (shard 1457) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1457_00 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RB_0RE0LB_1RF1RG_1LA0RD_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
