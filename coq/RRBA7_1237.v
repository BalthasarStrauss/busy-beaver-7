(* RRBA7_1237.v — 1 machine-checked BB(7) RRBA proofs (shard 1237) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1237_00 : ~halts (TM_from_str "1RB0RF_0LC0RF_1LD1LC_0LE1LF_1LA1RA_0RA1LG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
