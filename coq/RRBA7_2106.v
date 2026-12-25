(* RRBA7_2106.v — 1 machine-checked BB(7) RRBA proofs (shard 2106) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2106_00 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_1RE1LD_1RE1RF_0RA0RE_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
