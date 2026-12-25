(* RRBA7_1488.v — 1 machine-checked BB(7) RRBA proofs (shard 1488) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1488_00 : ~halts (TM_from_str "1RB1LC_1LA1LE_1RD---_0RF1RE_1LB0RD_1RG1LG_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
