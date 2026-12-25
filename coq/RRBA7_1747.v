(* RRBA7_1747.v — 1 machine-checked BB(7) RRBA proofs (shard 1747) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1747_00 : ~halts (TM_from_str "1RB1RF_0RC1RE_1LD1RB_0LE0LF_1RA0LD_1RE1RG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
