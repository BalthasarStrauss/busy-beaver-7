(* RRBA7_3166.v — 1 machine-checked BB(7) RRBA proofs (shard 3166) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3166_00 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0LG_1LE1LA_1RB---_1LG0RB_1LD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
