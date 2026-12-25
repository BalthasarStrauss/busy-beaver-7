(* RRBA7_2287.v — 1 machine-checked BB(7) RRBA proofs (shard 2287) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2287_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RG_---0LA_1LA0LF_0LC1LC_0RA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
