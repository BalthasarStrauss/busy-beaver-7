(* RRBA7_1536.v — 1 machine-checked BB(7) RRBA proofs (shard 1536) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1536_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_0LF0LA_1RG1RB_0RE---_1LC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
