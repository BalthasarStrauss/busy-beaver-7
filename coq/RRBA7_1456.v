(* RRBA7_1456.v — 1 machine-checked BB(7) RRBA proofs (shard 1456) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1456_00 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RA_1LA1RG_0RB1LF_1LA0LA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
