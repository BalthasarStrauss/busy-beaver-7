(* RRBA7_3401.v — 1 machine-checked BB(7) RRBA proofs (shard 3401) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3401_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LE1RD_1LE0LC_1RB0LF_1LD1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
