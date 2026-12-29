(* RRBA7_3570.v — 1 machine-checked BB(7) RRBA proofs (shard 3570) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3570_00 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1LE_1LA1RB_1LG1RF_0RB0RE_1RE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
