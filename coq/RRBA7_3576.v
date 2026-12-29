(* RRBA7_3576.v — 1 machine-checked BB(7) RRBA proofs (shard 3576) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3576_00 : ~halts (TM_from_str "1RB1RG_0RC1RF_0RD1LG_1RE---_0LF0RA_1LC1LE_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
