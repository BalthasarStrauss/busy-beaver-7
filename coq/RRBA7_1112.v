(* RRBA7_1112.v — 1 machine-checked BB(7) RRBA proofs (shard 1112) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1112_00 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1RF_0LE1LC_0RA1LC_0RG1LA_1RA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
