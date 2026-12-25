(* RRBA7_1444.v — 1 machine-checked BB(7) RRBA proofs (shard 1444) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1444_00 : ~halts (TM_from_str "1RB0RB_1RC0RC_1RD0LE_1LC1RG_1LF1RA_0LA1LB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
