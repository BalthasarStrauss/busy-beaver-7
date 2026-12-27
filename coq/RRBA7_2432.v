(* RRBA7_2432.v — 1 machine-checked BB(7) RRBA proofs (shard 2432) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2432_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RF_0LF1LE_1LA1LC_1RD0LG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
