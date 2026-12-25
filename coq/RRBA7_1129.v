(* RRBA7_1129.v — 1 machine-checked BB(7) RRBA proofs (shard 1129) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1129_00 : ~halts (TM_from_str "1RB1LC_0RC1RA_0LD1LE_1LB0RA_0RD0LF_---0LG_0LE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
