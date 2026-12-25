(* RRBA7_1449.v — 1 machine-checked BB(7) RRBA proofs (shard 1449) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1449_00 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA1RF_0RG0LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
