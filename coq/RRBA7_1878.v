(* RRBA7_1878.v — 1 machine-checked BB(7) RRBA proofs (shard 1878) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1878_00 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0RC_0LF0LE_0RB0LF_1RA0LC_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
