(* RRBA7_280.v — 1 machine-checked BB(7) RRBA proofs (shard 280) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_b4_k4_26000 mir=False *)
Lemma rrba_280_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_0RF0LD_1RA0RG_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 4%nat) 1%nat 4%nat 26000%N). vm_cast_no_check (eq_refl true). Qed.
