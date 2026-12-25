(* RRBA7_2164.v — 1 machine-checked BB(7) RRBA proofs (shard 2164) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2164_00 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RG_0LA1LD_1RF0LC_0LC---_0RF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
