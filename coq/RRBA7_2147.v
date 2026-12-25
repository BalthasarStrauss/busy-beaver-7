(* RRBA7_2147.v — 1 machine-checked BB(7) RRBA proofs (shard 2147) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2147_00 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_0LE0RG_1RG0LF_0LD1LB_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
