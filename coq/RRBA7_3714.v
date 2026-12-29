(* RRBA7_3714.v — 1 machine-checked BB(7) RRBA proofs (shard 3714) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3714_00 : ~halts (TM_from_str "1RB1LG_1LC1RG_---1LD_1RE0LB_1LA1RF_1RD1RE_0RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
