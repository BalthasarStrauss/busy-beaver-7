(* RRBA7_1734.v — 1 machine-checked BB(7) RRBA proofs (shard 1734) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1734_00 : ~halts (TM_from_str "1RB1RC_1RC1RG_0LD1RE_0LE1LD_1RF0LA_0RA0RF_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
