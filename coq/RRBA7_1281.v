(* RRBA7_1281.v — 1 machine-checked BB(7) RRBA proofs (shard 1281) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1281_00 : ~halts (TM_from_str "1RB1RA_0LC0LG_---1LD_1LE0LF_0RA1LE_1LC1RG_0RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
