(* RRBA7_1455.v — 1 machine-checked BB(7) RRBA proofs (shard 1455) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1455_00 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LD_1RE0RG_0LA1LF_1LE1RD_1RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
