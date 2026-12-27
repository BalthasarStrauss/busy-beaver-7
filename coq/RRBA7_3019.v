(* RRBA7_3019.v — 1 machine-checked BB(7) RRBA proofs (shard 3019) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3019_00 : ~halts (TM_from_str "1RB---_1LC1LF_0LA1LD_1RE1RE_0LG1RF_1LB0RE_1LG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
