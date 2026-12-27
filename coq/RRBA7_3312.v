(* RRBA7_3312.v — 1 machine-checked BB(7) RRBA proofs (shard 3312) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3312_00 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA1RF_0LD0LE_0RC1LA_1LC1RG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
