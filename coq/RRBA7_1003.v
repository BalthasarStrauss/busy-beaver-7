(* RRBA7_1003.v — 1 machine-checked BB(7) RRBA proofs (shard 1003) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1003_00 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD0LF_1LA1RB_0RF1RB_1LC1RG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
