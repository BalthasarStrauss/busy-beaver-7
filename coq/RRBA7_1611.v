(* RRBA7_1611.v — 1 machine-checked BB(7) RRBA proofs (shard 1611) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1611_00 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD1LA_1LB0RE_1LF1RE_1LG1LC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
