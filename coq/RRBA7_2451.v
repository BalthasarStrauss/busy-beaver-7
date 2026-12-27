(* RRBA7_2451.v — 1 machine-checked BB(7) RRBA proofs (shard 2451) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2451_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LA_0RC0RE_1RF1RG_1RA0LC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
