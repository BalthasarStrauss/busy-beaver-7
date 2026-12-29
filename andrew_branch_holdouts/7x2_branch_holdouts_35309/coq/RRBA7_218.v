(* RRBA7_218.v — 1 machine-checked BB(7) RRBA proofs (shard 218) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_218_00 : ~halts (TM_from_str "1RB1RF_1LC0LE_0LD1LD_1RE0LC_0RE1RA_1RG---_0LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
