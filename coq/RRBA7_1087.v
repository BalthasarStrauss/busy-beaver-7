(* RRBA7_1087.v — 1 machine-checked BB(7) RRBA proofs (shard 1087) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1087_00 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LE0RD_0LF1RC_0LA1LC_1LF0LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
