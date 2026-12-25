(* RRBA7_1832.v — 1 machine-checked BB(7) RRBA proofs (shard 1832) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1832_00 : ~halts (TM_from_str "1RB1RE_1LC0RD_0LD1LC_0RA1LC_0RA1RF_1RG1RA_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
