(* RRBA7_2503.v — 1 machine-checked BB(7) RRBA proofs (shard 2503) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2503_00 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RE1RD_0RG1LE_1RA0LF_0RC0LD_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
