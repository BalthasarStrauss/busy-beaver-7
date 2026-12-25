(* RRBA7_1415.v — 1 machine-checked BB(7) RRBA proofs (shard 1415) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1415_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_0LB0LF_1RB0RF_1RB1LE_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
