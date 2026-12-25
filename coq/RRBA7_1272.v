(* RRBA7_1272.v — 1 machine-checked BB(7) RRBA proofs (shard 1272) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1272_00 : ~halts (TM_from_str "1RB1LE_1LC1LG_1RE1LD_0LE0RF_1RF0LD_0RC0RG_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
