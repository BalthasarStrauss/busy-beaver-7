(* RRBA7_3389.v — 1 machine-checked BB(7) RRBA proofs (shard 3389) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3389_00 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1LG_1RE1RD_---0RF_0LG0RF_0LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
