(* RRBA7_265.v — 1 machine-checked BB(7) RRBA proofs (shard 265) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RE1 mir=False *)
Lemma rrba_265_00 : ~halts (TM_from_str "1RB---_1LC0RB_0LG1LD_1LE1LB_1RF1LG_1LB1RF_1RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 6%nat 40000%N). vm_cast_no_check (eq_refl true). Qed.
