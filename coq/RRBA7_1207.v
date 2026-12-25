(* RRBA7_1207.v — 1 machine-checked BB(7) RRBA proofs (shard 1207) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1207_00 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RD1LB_0LC0RE_0LG1RF_0RA0LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
