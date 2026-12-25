(* RRBA7_1178.v — 1 machine-checked BB(7) RRBA proofs (shard 1178) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1178_00 : ~halts (TM_from_str "1RB1LD_1LC---_1LE0RD_1RF0LC_1LD1LE_1RA0RG_1RC1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
