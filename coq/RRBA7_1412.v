(* RRBA7_1412.v — 1 machine-checked BB(7) RRBA proofs (shard 1412) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1412_00 : ~halts (TM_from_str "1RB1LG_1RC1LB_1LD0RC_0LA1LE_---0LF_1RG1RF_1LA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
