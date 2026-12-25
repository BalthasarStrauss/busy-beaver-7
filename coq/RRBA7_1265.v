(* RRBA7_1265.v — 1 machine-checked BB(7) RRBA proofs (shard 1265) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1265_00 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LC_1RA1RF_1RE1LF_---1LA_1RD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
