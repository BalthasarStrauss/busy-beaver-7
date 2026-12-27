(* RRBA7_3151.v — 1 machine-checked BB(7) RRBA proofs (shard 3151) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3151_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LD_0RD1RE_1RA1LF_0RC0LA_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
