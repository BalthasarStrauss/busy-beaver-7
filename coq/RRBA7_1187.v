(* RRBA7_1187.v — 1 machine-checked BB(7) RRBA proofs (shard 1187) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1187_00 : ~halts (TM_from_str "1RB1RA_0LB1LC_1LD1RE_0LE0LF_0RA0LC_0LE1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
