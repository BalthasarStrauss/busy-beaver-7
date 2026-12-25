(* RRBA7_2031.v — 1 machine-checked BB(7) RRBA proofs (shard 2031) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2031_00 : ~halts (TM_from_str "1RB---_0LC0RG_1LD0LB_0RE1LF_1LC1RD_0LC1LA_0RB0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
