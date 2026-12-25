(* RRBA7_2154.v — 1 machine-checked BB(7) RRBA proofs (shard 2154) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2154_00 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB0RE_1LC1RC_0RF1RD_0LF1LA_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
