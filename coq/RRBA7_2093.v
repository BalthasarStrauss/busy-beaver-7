(* RRBA7_2093.v — 1 machine-checked BB(7) RRBA proofs (shard 2093) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2093_00 : ~halts (TM_from_str "1RB0LA_0RC1LD_0LD1RE_1LA1RF_0LD0RG_0RB1RG_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
