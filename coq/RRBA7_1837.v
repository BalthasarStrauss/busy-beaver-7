(* RRBA7_1837.v — 1 machine-checked BB(7) RRBA proofs (shard 1837) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1837_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1RD_0RA1LE_0RA0LC_0LD0LG_0LE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
