(* RRBA7_1476.v — 1 machine-checked BB(7) RRBA proofs (shard 1476) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1476_00 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RA1LC_1LB1LA_1RF1RG_0RC0LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
