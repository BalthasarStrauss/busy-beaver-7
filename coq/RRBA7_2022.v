(* RRBA7_2022.v — 1 machine-checked BB(7) RRBA proofs (shard 2022) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2022_00 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RF_0RE0LA_0LC0RB_1RG0RD_0LG1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
