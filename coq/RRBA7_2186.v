(* RRBA7_2186.v — 1 machine-checked BB(7) RRBA proofs (shard 2186) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2186_00 : ~halts (TM_from_str "1RB1RG_0LC1LF_1RF1RD_1LE1RE_1RC0LB_0RA1LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
