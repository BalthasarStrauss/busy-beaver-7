(* RRBA7_3723.v — 1 machine-checked BB(7) RRBA proofs (shard 3723) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3723_00 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RB_0RE0LC_1RA0LF_0LG1RE_1LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
