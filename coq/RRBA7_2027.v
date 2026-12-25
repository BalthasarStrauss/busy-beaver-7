(* RRBA7_2027.v — 1 machine-checked BB(7) RRBA proofs (shard 2027) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2027_00 : ~halts (TM_from_str "1RB---_1LC0RF_0RE1LD_1RE1LG_1RB0LF_0LC1LE_1RC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
