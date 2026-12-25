(* RRBA7_1539.v — 1 machine-checked BB(7) RRBA proofs (shard 1539) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1539_00 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LE1LD_0RD1LA_0LF---_1RD0LG_0RC0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
