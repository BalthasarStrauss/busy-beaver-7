(* RRBA7_1314.v — 1 machine-checked BB(7) RRBA proofs (shard 1314) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1314_00 : ~halts (TM_from_str "1RB1LA_1LB0RC_0LG1LD_0LE---_1LF1RF_0RA0LC_0RA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
