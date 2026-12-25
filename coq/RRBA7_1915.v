(* RRBA7_1915.v — 1 machine-checked BB(7) RRBA proofs (shard 1915) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1915_00 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LA0LC_0LF1LE_1RF1LD_1LC0RE_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
