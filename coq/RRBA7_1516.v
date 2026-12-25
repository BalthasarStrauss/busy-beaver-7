(* RRBA7_1516.v — 1 machine-checked BB(7) RRBA proofs (shard 1516) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1516_00 : ~halts (TM_from_str "1RB0LB_1LC0RB_1RD0LC_0LA1RE_1RF0RG_0RE0LE_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
