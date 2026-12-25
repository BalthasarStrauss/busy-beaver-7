(* RRBA7_1628.v — 1 machine-checked BB(7) RRBA proofs (shard 1628) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1628_00 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RB_0LE0LG_1RF0LD_0LG1RG_1RE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
