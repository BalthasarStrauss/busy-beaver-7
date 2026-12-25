(* RRBA7_1085.v — 1 machine-checked BB(7) RRBA proofs (shard 1085) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1085_00 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0LF_0RE1LA_1LA---_1LG1LC_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
