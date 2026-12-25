(* RRBA7_1079.v — 1 machine-checked BB(7) RRBA proofs (shard 1079) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1079_00 : ~halts (TM_from_str "1RB0LG_1RC1LC_1LD0RE_1LA1LC_0LF1RC_1LF0LD_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
