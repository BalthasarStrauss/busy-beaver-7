(* RRBA7_2241.v — 1 machine-checked BB(7) RRBA proofs (shard 2241) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2241_00 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1LA_1LE1RG_1RF1RA_0LC1LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
