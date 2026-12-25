(* RRBA7_1374.v — 1 machine-checked BB(7) RRBA proofs (shard 1374) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1374_00 : ~halts (TM_from_str "1RB1LE_1LC---_0LE1RD_0RF0RC_0LA1LD_1RA0RG_1RE0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
