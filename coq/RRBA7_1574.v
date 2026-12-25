(* RRBA7_1574.v — 1 machine-checked BB(7) RRBA proofs (shard 1574) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1574_00 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD0RA_1LB---_0LF0LA_1LG1LE_1RC1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
