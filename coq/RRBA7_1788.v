(* RRBA7_1788.v — 1 machine-checked BB(7) RRBA proofs (shard 1788) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1788_00 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1LC_1LA1LG_1RF1RB_1LC0LB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
