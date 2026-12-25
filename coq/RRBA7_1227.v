(* RRBA7_1227.v — 1 machine-checked BB(7) RRBA proofs (shard 1227) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1227_00 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LD0LC_0LE0LG_1LF0RG_1RB0RA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
