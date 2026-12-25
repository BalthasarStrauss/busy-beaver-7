(* RRBA7_1288.v — 1 machine-checked BB(7) RRBA proofs (shard 1288) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1288_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_0RD1RC_1LD0LA_0LF0LB_---0RG_1RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
