(* RRBA7_3081.v — 1 machine-checked BB(7) RRBA proofs (shard 3081) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3081_00 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD0RA_1LE1LG_0LA1LF_1LA---_1LC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
